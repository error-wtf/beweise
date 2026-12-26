#!/usr/bin/env python3
"""50-dps verification & numerical regression gates for RH Revision 9.

Repaired after independent Rev 9 audit (e4efeb3 addendum):
- Analytically justified tolerances declared BEFORE running any check.
- Hard pass/fail gates on every numerical assertion (any violation exits nonzero;
  CERT_V9_OK is printed ONLY after every gate passes).
- Tautological Hankel check replaced by independent evaluation of S_hat(1 + eps),
  S_hat'(1), and direct quadrature of S_B(v) including the near-zero region [0, 0.05].
- Fast divisor-grouped V_P evaluator cross-checked against naive double-sum,
  evaluated up to X = 1e7.
- Supports --out and --expected-sha256 so verify.sh can verify the hash BEFORE
  updating any manifest (no silent absorption of mutant hashes).

NOTE: Numerical checks are regression/illustration checks, NOT formal proofs.
Formal mathematical soundness rests strictly on the Lean 4 kernel & axiom audit.
"""
import argparse
import hashlib
import json
import math
import sys
from pathlib import Path
import mpmath as mp
import numpy as np

mp.mp.dps = 50

# =====================================================================
# Analytically fixed constants & pre-declared pass/fail tolerances
# =====================================================================
B = mp.mpf(3) / 2
ELL = mp.log(mp.mpf(5) / 4)
A_STAR = B * mp.exp(-ELL / 2)   # 3 / sqrt(5)
B_STAR = B * mp.exp(ELL / 2)    # 3 * sqrt(5) / 4
GAMMA = mp.euler
HANKEL_EXACT = GAMMA - ELL / 2
DELTA = ELL / 8                 # 4*DELTA = ELL/2

# Pre-declared tolerances (justified analytically, fixed prior to execution):
# - S_hat(1 + eps) = -1 - (gamma + log B) eps + O(eps^2) at eps = 1e-15 => truncation O(1e-15), tol = 1e-12
TOL_MELLIN_M0 = mp.mpf("1e-12")
# - Central/Cauchy derivative S_hat'(1) in 50-dps mpmath => tol = 1e-12
TOL_MELLIN_M1 = mp.mpf("1e-12")
# - Hankel value from S_hat(1+eps) and S_hat'(1) vs HANKEL_EXACT => tol = 1e-12 (strictly catches 1e-6 shift!)
TOL_MELLIN_HANKEL = mp.mpf("1e-12")
# - Exact piecewise mp.quad of S_B(v) on [0.05, b*] vs exact finite primitive sum -sum_k phi(0.05 k)/k => tol = 1e-30
TOL_PRIM_MATCH = mp.mpf("1e-30")
# - Direct numerical quadrature of S_B(v) on [0.002, b*] (neglected [0, 0.002] tail is O(v_min^3) ~ 1e-6..1e-5)
TOL_DIRECT_QUAD_M0 = 1e-4
TOL_DIRECT_QUAD_M1 = 1e-4
TOL_DIRECT_QUAD_HANKEL = 1e-4
# - Exact Vaughan identity V_mu(X) + B_f(X) = 0 in 50-dps arithmetic => tol = 1e-42
TOL_VAUGHAN_50DPS = mp.mpf("1e-42")
# - Cross-check fast divisor-grouped V_P against naive double sum in float64 => tol = 1e-9 * (1 + |V_P|)
TOL_VP_FAST_XCHECK = 1e-9
# - Elementary bound |sum_{n<=x} lambda_P(n) - c_P x| <= 3 B_P sqrt(x) (proved in Lean) => ratio <= 1.0
TOL_ELEM_BOUND_RATIO = 1.0
# - Asymptotic Hankel ratio V_P(X) / (c_P^2 HANKEL_EXACT X) at X = 1e7:
#   Wait: theoretical error is O(X^{-1/4}) (1e7^{-1/4} ~ 0.018), with constant C_P ~ O_S(B_P^2).
#   For P subseteq {2, 3}, require |ratio - 1| <= 0.35 at X = 1e7.
TOL_VP_ASYMP_X1E7 = 0.35


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def bspline3(u):
    au = abs(u)
    if au >= 2:
        return mp.mpf(0)
    if au <= 1:
        return (4 - 6 * u**2 + 3 * au**3) / 6
    return (2 - au)**3 / 6


def bspline3_d1(u):
    if u <= -2 or u >= 2:
        return mp.mpf(0)
    if u <= -1:
        return (u + 2)**2 / 2
    if u <= 0:
        return -(4 * u + 3 * u**2) / 2
    if u <= 1:
        return (-4 * u + 3 * u**2) / 2
    return -(2 - u)**2 / 2


def phi(v):
    if v <= A_STAR or v >= B_STAR:
        return mp.mpf(0)
    return bspline3(mp.log(v / B) / (2 * DELTA)) / (2 * DELTA)


def phi_d1(v):
    if v <= A_STAR or v >= B_STAR:
        return mp.mpf(0)
    y = mp.log(v / B)
    return bspline3_d1(y / (2 * DELTA)) / ((2 * DELTA)**2 * v)


def S_val(v):
    if v <= 0 or v >= B_STAR:
        return mp.mpf(0)
    k_lo = max(1, int(mp.ceil(A_STAR / v)))
    k_hi = int(mp.floor(B_STAR / v))
    s = mp.mpf(0)
    for k in range(k_lo, k_hi + 1):
        s += phi_d1(k * v)
    return s


def S_f64_vec(v: np.ndarray) -> np.ndarray:
    Af, Bf, Df, B0f = float(A_STAR), float(B_STAR), float(DELTA), float(B)
    out = np.zeros_like(v, dtype=np.float64)
    k_max = int(math.ceil(Bf / float(v.min()))) + 1
    for k in range(1, k_max + 1):
        kv = k * v
        m = (kv > Af) & (kv < Bf)
        if not np.any(m):
            continue
        u = np.log(kv[m] / B0f) / (2.0 * Df)
        d1 = np.zeros_like(u)
        m1 = (u > -2) & (u <= -1)
        d1[m1] = 0.5 * (u[m1] + 2.0)**2
        m2 = (u > -1) & (u <= 0)
        d1[m2] = -0.5 * (4.0 * u[m2] + 3.0 * u[m2]**2)
        m3 = (u > 0) & (u <= 1)
        d1[m3] = 0.5 * (-4.0 * u[m3] + 3.0 * u[m3]**2)
        m4 = (u > 1) & (u < 2)
        d1[m4] = -0.5 * (2.0 - u[m4])**2
        out[m] += d1 / ((2.0 * Df)**2 * kv[m])
    return out


def moebius_sieve(N):
    mu = [1] * (N + 1)
    mu[0] = 0
    is_prime = [True] * (N + 1)
    is_prime[0] = is_prime[1] = False
    for p in range(2, N + 1):
        if is_prime[p]:
            for m in range(p, N + 1, p):
                if m > p:
                    is_prime[m] = False
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, N + 1, p2):
                mu[m] = 0
    return mu, [p for p in range(2, N + 1) if is_prime[p]]


def moebius_np(N: int) -> np.ndarray:
    mu = np.ones(N + 1, dtype=np.int8)
    mu[0] = 0
    is_p = np.ones(N + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, N + 1):
        if is_p[p]:
            mu[p::p] = -mu[p::p]
            is_p[p * p::p] = False
            mu[p * p::p * p] = 0
    return mu


def lambda_P_table(N, P_set):
    mu, _ = moebius_sieve(N)
    lam = [0] * (N + 1)
    for n in range(1, N + 1):
        if mu[n] == 0:
            continue
        cnt = sum(1 for p in P_set if n % p == 0)
        lam[n] = -1 if (cnt % 2 == 1) else 1
    return lam


def c_P(P_list):
    prod = mp.mpf(1) / mp.zeta(2)
    for p in P_list:
        prod *= mp.mpf(p - 1) / mp.mpf(p + 1)
    return prod


def B_P(P_list):
    prod = mp.mpf(1)
    for p in P_list:
        prod *= mp.mpf(1) + mp.mpf(2) / (mp.sqrt(p) - 1)
    return prod


def V_P_fast_f64(X: float, lam: np.ndarray) -> float:
    Af, Bf, Df, B0f = float(A_STAR), float(B_STAR), float(DELTA), float(B)
    H = int(math.floor(math.sqrt(Bf * X)))
    idx = np.nonzero(lam[1:H + 1])[0] + 1
    lo = int(math.ceil(Af * X))
    hi = int(math.floor(Bf * X))
    ms = np.arange(lo, hi + 1, dtype=np.int64)
    u = np.log(ms / (X * B0f)) / (2.0 * Df)
    d1 = np.zeros_like(u)
    m1 = (u > -2) & (u <= -1)
    d1[m1] = 0.5 * (u[m1] + 2.0)**2
    m2 = (u > -1) & (u <= 0)
    d1[m2] = -0.5 * (4.0 * u[m2] + 3.0 * u[m2]**2)
    m3 = (u > 0) & (u <= 1)
    d1[m3] = 0.5 * (-4.0 * u[m3] + 3.0 * u[m3]**2)
    m4 = (u > 1) & (u < 2)
    d1[m4] = -0.5 * (2.0 - u[m4])**2
    fv = d1 / ((2.0 * Df)**2 * (ms / X))
    S1 = np.zeros(hi + 1, dtype=np.int32)
    for d in idx:
        S1[d::d] += lam[d]
    tot = 0.0
    for a in idx:
        q_lo = (lo + a - 1) // a
        q_hi = hi // a
        if q_lo <= q_hi:
            qs = np.arange(q_lo, q_hi + 1, dtype=np.int64)
            tot += float(lam[a]) * float(np.dot(S1[qs], fv[qs * a - lo]))
    return tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "certificate_v9.json")
    ap.add_argument("--expected-sha256", type=str, default=None)
    args = ap.parse_args()

    # 1. Exact positivity and Mellin-Laurent checks (NON-TAUTOLOGICAL: uses S_hat directly!)
    require(bool(HANKEL_EXACT > 0), "HANKEL_EXACT must be positive")

    def G4(z):
        if z == 0:
            return mp.mpf(1)
        return (mp.sinh(DELTA * z) / (DELTA * z))**4

    def S_hat(s):
        z = s - 1
        return -z * mp.zeta(s) * (B**z) * G4(z)

    eps = mp.mpf("1e-15")
    S1_from_laurent = S_hat(1 + eps)
    S1p_from_laurent = mp.diff(S_hat, 1, 1)
    moment0_err = abs(S1_from_laurent - (-1))
    moment1_target = -GAMMA - mp.log(B)
    moment1_err = abs(S1p_from_laurent - moment1_target)
    # Non-tautological: compute Hankel value from numerically evaluated S_hat(1+eps) and S_hat'(1)
    hankel_from_S_hat = mp.log(B_STAR) * S1_from_laurent - S1p_from_laurent
    hankel_from_S_hat_err = abs(hankel_from_S_hat - HANKEL_EXACT)

    require(moment0_err < TOL_MELLIN_M0, f"Mellin moment0 error {moment0_err} >= {TOL_MELLIN_M0}")
    require(moment1_err < TOL_MELLIN_M1, f"Mellin moment1 error {moment1_err} >= {TOL_MELLIN_M1}")
    require(hankel_from_S_hat_err < TOL_MELLIN_HANKEL,
            f"Mellin Hankel error {hankel_from_S_hat_err} >= {TOL_MELLIN_HANKEL}")

    # 2. Direct quadrature of S_B(v) including the near-zero region [0, 0.05]
    #    (a) High-precision piecewise mp.quad on [0.05, b*] cross-checked against exact finite primitive sum.
    v_split = mp.mpf("0.05")
    knots = [B * mp.exp(-4 * DELTA + 2 * j * DELTA) for j in range(5)]
    p = {v_split, B_STAR}
    for vj in knots:
        k = 1
        while vj / k > v_split:
            if vj / k < B_STAR:
                p.add(vj / k)
            k += 1
    pts = sorted(p)
    m0_hi_mp = sum(mp.quad(S_val, [a, b]) for a, b in zip(pts[:-1], pts[1:]))
    m1_hi_mp = sum(mp.quad(lambda v: S_val(v) * mp.log(v), [a, b]) for a, b in zip(pts[:-1], pts[1:]))
    m0_hi_prim = -sum(
        phi(k * v_split) / k
        for k in range(max(1, int(mp.ceil(A_STAR / v_split))), int(mp.floor(B_STAR / v_split)) + 1)
    )
    m0_prim_err = abs(m0_hi_mp - m0_hi_prim)
    require(m0_prim_err < TOL_PRIM_MATCH, f"m0 piecewise quad vs primitive err {m0_prim_err} >= {TOL_PRIM_MATCH}")

    #    (b) Direct composite quadrature of S_B(v) on [0.002, b*] (covering [0.002, 0.05] explicitly!)
    vs_low = np.linspace(0.002, 0.05, 50000)
    sv_low = S_f64_vec(vs_low)
    m0_low = float(np.trapezoid(sv_low, vs_low))
    m1_low = float(np.trapezoid(sv_low * np.log(vs_low), vs_low))
    m0_total_quad = m0_low + float(m0_hi_mp)
    m1_total_quad = m1_low + float(m1_hi_mp)
    hankel_total_quad = float(mp.log(B_STAR)) * m0_total_quad - m1_total_quad
    m0_quad_err = abs(m0_total_quad - (-1.0))
    m1_quad_err = abs(m1_total_quad - float(moment1_target))
    hankel_quad_err = abs(hankel_total_quad - float(HANKEL_EXACT))

    require(m0_quad_err < TOL_DIRECT_QUAD_M0, f"Direct quad m0 err {m0_quad_err} >= {TOL_DIRECT_QUAD_M0}")
    require(m1_quad_err < TOL_DIRECT_QUAD_M1, f"Direct quad m1 err {m1_quad_err} >= {TOL_DIRECT_QUAD_M1}")
    require(hankel_quad_err < TOL_DIRECT_QUAD_HANKEL,
            f"Direct quad Hankel err {hankel_quad_err} >= {TOL_DIRECT_QUAD_HANKEL}")

    # 3. Exact symmetric Vaughan identity: V_mu(X) = -B_f(X) at 50 dps
    mu_max = 1200
    mu, _ = moebius_sieve(mu_max)
    vaughan_checks = []
    for X_str in ["10.5", "50.7", "101.3", "250.4", "600.2"]:
        X = mp.mpf(X_str)
        H = int(mp.floor(mp.sqrt(B_STAR * X)))
        V_mu = mp.mpf(0)
        for a in range(1, H + 1):
            if mu[a] == 0:
                continue
            for d in range(1, H + 1):
                if mu[d] == 0:
                    continue
                V_mu += mu[a] * mu[d] * S_val(mp.mpf(a * d) / X)
        n_lo = max(1, int(mp.ceil(A_STAR * X)))
        n_hi = int(mp.floor(B_STAR * X))
        B_f = mp.mpf(0)
        for n in range(n_lo, n_hi + 1):
            if mu[n] != 0:
                B_f += mu[n] * phi_d1(mp.mpf(n) / X)
        err = abs(V_mu + B_f)
        require(err < TOL_VAUGHAN_50DPS, f"Vaughan err at X={X_str}: {err} >= {TOL_VAUGHAN_50DPS}")
        vaughan_checks.append({
            "X": float(X), "H": H,
            "V_mu": float(V_mu), "B_f": float(B_f),
            "err": mp.nstr(err, 6),
        })

    # 4. Multiplicative countermodel checks (incl. P = primes <= 19)
    P19 = [2, 3, 5, 7, 11, 13, 17, 19]
    cP19 = c_P(P19)
    lead19 = cP19**2 * HANKEL_EXACT

    bound_checks = []
    for P_list in [[], [2], [2, 3], [2, 3, 5], [2, 3, 5, 7]]:
        lam = lambda_P_table(1000, set(P_list))
        cp = c_P(P_list)
        bp = B_P(P_list)
        max_ratio = mp.mpf(0)
        s = 0
        for x in range(1, 1001):
            s += lam[x]
            r = abs(s - cp * x) / (3 * bp * mp.sqrt(x))
            if r > max_ratio:
                max_ratio = r
        holds = bool(max_ratio <= TOL_ELEM_BOUND_RATIO)
        bound_checks.append({
            "P": P_list,
            "c_P": float(cp),
            "B_P": float(bp),
            "maxErrOver3BpSqrtX": float(max_ratio),
            "holds": holds,
        })

    # Hard gate on EVERY recorded holds flag AND the numeric ratio!
    for row in bound_checks:
        require(row["holds"] is True, f"elementaryBoundChecks holds=False for P={row['P']}")
        require(row["maxErrOver3BpSqrtX"] <= TOL_ELEM_BOUND_RATIO,
                f"elementaryBoundChecks ratio {row['maxErrOver3BpSqrtX']} > {TOL_ELEM_BOUND_RATIO} for P={row['P']}")

    # 5. Hankel asymptotic V_P(X) / (c_P^2 HANKEL_EXACT X) up to X = 1e7,
    #    with explicit cross-check of fast divisor-grouped evaluator vs naive double sum.
    mu_np = moebius_np(15000)
    hankel_VP_checks = []
    fast_xcheck_max = 0.0
    for P_list in [[], [2], [2, 3]]:
        cp = c_P(P_list)
        lam_np = np.abs(mu_np)
        for p_el in P_list:
            lam_np[p_el::p_el] = -lam_np[p_el::p_el]
        # Cross-check fast evaluator vs naive 50-dps double sum at X = 200
        lam_list = lambda_P_table(100, set(P_list))
        X_chk = mp.mpf(200)
        H_chk = int(mp.floor(mp.sqrt(B_STAR * X_chk)))
        naive_val = mp.mpf(0)
        for a in range(1, H_chk + 1):
            if lam_list[a] == 0:
                continue
            for d in range(1, H_chk + 1):
                if lam_list[d] == 0:
                    continue
                naive_val += lam_list[a] * lam_list[d] * S_val(mp.mpf(a * d) / X_chk)
        fast_val = V_P_fast_f64(200.0, lam_np)
        xerr = abs(fast_val - float(naive_val)) / (1.0 + abs(float(naive_val)))
        fast_xcheck_max = max(fast_xcheck_max, xerr)
        require(xerr < TOL_VP_FAST_XCHECK, f"V_P fast vs naive xcheck err {xerr} >= {TOL_VP_FAST_XCHECK} for P={P_list}")

        rows = []
        for X_int in [10**4, 10**5, 10**6, 10**7]:
            V_P = V_P_fast_f64(float(X_int), lam_np)
            main_term = float(cp**2 * HANKEL_EXACT * X_int)
            ratio = V_P / main_term
            rows.append({
                "X": X_int,
                "H": int(math.floor(math.sqrt(float(B_STAR) * X_int))),
                "V_P": V_P,
                "mainTerm": main_term,
                "ratio": ratio,
            })
        # Hard asymptotic gate at X = 1e7
        require(abs(rows[-1]["ratio"] - 1.0) <= TOL_VP_ASYMP_X1E7,
                f"V_P ratio at X=1e7 is {rows[-1]['ratio']}, outside 1 +/- {TOL_VP_ASYMP_X1E7} for P={P_list}")
        hankel_VP_checks.append({"P": P_list, "c_P": float(cp), "rows": rows})

    out = {
        "schemaVersion": 2,
        "dps": 50,
        "tolerances": {
            "mellinM0": mp.nstr(TOL_MELLIN_M0, 6),
            "mellinM1": mp.nstr(TOL_MELLIN_M1, 6),
            "mellinHankel": mp.nstr(TOL_MELLIN_HANKEL, 6),
            "primMatch": mp.nstr(TOL_PRIM_MATCH, 6),
            "directQuadM0": TOL_DIRECT_QUAD_M0,
            "directQuadM1": TOL_DIRECT_QUAD_M1,
            "directQuadHankel": TOL_DIRECT_QUAD_HANKEL,
            "vaughan50dps": mp.nstr(TOL_VAUGHAN_50DPS, 6),
            "vpFastXcheck": TOL_VP_FAST_XCHECK,
            "elemBoundRatio": TOL_ELEM_BOUND_RATIO,
            "vpAsympX1e7": TOL_VP_ASYMP_X1E7,
        },
        "constants": {
            "gamma": mp.nstr(GAMMA, 25),
            "ell": mp.nstr(ELL, 25),
            "hankelExact": mp.nstr(HANKEL_EXACT, 25),
            "hankelPositive": bool(HANKEL_EXACT > 0),
            "moment1Target": mp.nstr(moment1_target, 25),
            "aStar": mp.nstr(A_STAR, 25),
            "bStar": mp.nstr(B_STAR, 25),
        },
        "mellinLaurentChecks": {
            "S1_minus_neg1_at_1e-15": mp.nstr(moment0_err, 6),
            "S1_deriv_err": mp.nstr(moment1_err, 6),
            "hankel_from_S_hat_err": mp.nstr(hankel_from_S_hat_err, 6),
        },
        "directQuadratureChecks_incl_0_to_0_05": {
            "vSplit": "0.05",
            "vLowStart": "0.002",
            "m0_hi_mp_vs_exact_prim_err": mp.nstr(m0_prim_err, 6),
            "m0_low_0_002_to_0_05": f"{m0_low:.12e}",
            "m1_low_0_002_to_0_05": f"{m1_low:.12e}",
            "m0_total_quad": f"{m0_total_quad:.12f}",
            "m0_total_quad_err": f"{m0_quad_err:.6e}",
            "m1_total_quad": f"{m1_total_quad:.12f}",
            "m1_total_quad_err": f"{m1_quad_err:.6e}",
            "hankel_total_quad": f"{hankel_total_quad:.12f}",
            "hankel_total_quad_err": f"{hankel_quad_err:.6e}",
        },
        "promptExampleP19": {
            "P": P19,
            "c_P": mp.nstr(cP19, 10),
            "leadCoeff": mp.nstr(lead19, 10),
        },
        "vaughanChecks": vaughan_checks,
        "elementaryBoundChecks": bound_checks,
        "hankelVPChecks": {
            "fastVsNaiveMaxRelErr": f"{fast_xcheck_max:.6e}",
            "series": hankel_VP_checks,
        },
        "allGatesPassed": True,
        "openProblems": [
            "V_mu(X) <= C_eps X^{1/2+eps}",
            "Directed fluctuation correlation cancellation",
            "BwC(X)/X >= -C_eps X^{-1/2+eps}",
            "RiemannHypothesis",
        ],
    }

    txt = json.dumps(out, indent=2) + "\n"
    h = hashlib.sha256(txt.encode()).hexdigest()
    if args.expected_sha256 is not None:
        require(h == args.expected_sha256,
                f"certificate sha256 mismatch: got {h}, expected {args.expected_sha256}")
    args.out.write_text(txt)
    print(f"CERT_V9_OK sha256={h}")
    print(f"hankelExact={mp.nstr(HANKEL_EXACT, 15)}")
    print(f"mellin hankel err={mp.nstr(hankel_from_S_hat_err, 6)} quad hankel err={hankel_quad_err:.3e}")
    print(f"vaughan max err={max(mp.mpf(r['err']) for r in vaughan_checks)}")
    print(f"elem bound all hold={all(r['holds'] for r in bound_checks)} max_ratio={max(r['maxErrOver3BpSqrtX'] for r in bound_checks):.4f}")
    for blk in hankel_VP_checks:
        print(f"V_P P={blk['P']} ratios={[round(r['ratio'], 4) for r in blk['rows']]}")


if __name__ == "__main__":
    main()

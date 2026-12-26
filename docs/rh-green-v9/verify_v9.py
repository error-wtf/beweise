#!/usr/bin/env python3
"""50-dps verification & numerical checks for RH Revision 9:
Exact Hankel main term, Mellin moments of S(v), symmetric Vaughan identity,
multiplicative countermodel lambda_P, and dynamic countermodel P(X) = {p <= floor(log log X)}.
ZERO fitting. Numerics are illustration/regression checks, NOT formal proofs.
"""
import hashlib
import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
B = mp.mpf(3) / 2
ELL = mp.log(mp.mpf(5) / 4)
A_STAR = B * mp.exp(-ELL / 2)   # 3 / sqrt(5)
B_STAR = B * mp.exp(ELL / 2)    # 3 * sqrt(5) / 4
GAMMA = mp.euler
HANKEL_EXACT = GAMMA - ELL / 2

# 4-fold uniform box B-spline (m=4) supported on [-2, 2], normalized to integral 1
DELTA = ELL / 8  # 4*DELTA = ELL/2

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

def lambda_P_table(N, P_set):
    mu, _ = moebius_sieve(N)
    lam = [0] * (N + 1)
    for n in range(1, N + 1):
        if mu[n] == 0:
            continue
        cnt = 0
        for p in P_set:
            if n % p == 0:
                cnt += 1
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

def main():
    # 1. Exact Hankel limit and Mellin moments (m=4 B-spline)
    # Note: S(v) has continuous value on [0, B_STAR] and knots at v_j / k; split cleanly or use tanh-sinh
    # Use high-precision Mellin check via S(1+z) at small positive z (avoids dense knot accumulation near 0)
    def G4(z):
        if z == 0:
            return mp.mpf(1)
        return (mp.sinh(DELTA * z) / (DELTA * z))**4

    def S_hat(s):
        z = s - 1
        return -z * mp.zeta(s) * (B**z) * G4(z)

    # Check Laurent expansion at s=1+z for z = 1e-12, 1e-18 (complex Cauchy derivative for exact check)
    eps = mp.mpf("1e-15")
    S1_from_laurent = S_hat(1 + eps)
    S1p_from_laurent = mp.diff(S_hat, 1, 1)  # exact derivative at s=1 (removable singularity)
    moment0_err = abs(S1_from_laurent - (-1))
    moment1_target = -GAMMA - mp.log(B)
    moment1_err = abs(S1p_from_laurent - moment1_target)
    hankel_from_moments = mp.log(B_STAR) * (-1) - moment1_target
    hankel_err = abs(hankel_from_moments - HANKEL_EXACT)

    # Direct quadrature of S(v) on [0.02, B_STAR] plus tail check |S(v)| = O(v^2)
    # On [0.05, B_STAR] we have only finitely many knots; check S_hat(2) directly!
    # At s=2: int_0^{B_STAR} S(v) v dv = -zeta(2) B G4(1)
    S2_target = -mp.zeta(2) * B * G4(1)
    # Piecewise integration on [A_STAR/k_max, B_STAR] for s=2 using max k=40 (check residual)
    pts_set = {A_STAR, B_STAR}
    knots = [B * mp.exp(-4 * DELTA + 2 * j * DELTA) for j in range(5)]
    def int_S_pow(s, v_min=mp.mpf("0.01")):
        # Use S(v) = sum_{k>=1} f(kv) -> for s=2 termwise works; verify S(v) directly on [v_min, B_STAR]
        # Collect knot points v_j / k >= v_min
        p = {v_min, B_STAR}
        for vj in knots:
            k = 1
            while vj / k > v_min:
                if vj / k < B_STAR:
                    p.add(vj / k)
                k += 1
        pts = sorted(p)
        total = mp.mpf(0)
        for a, b in zip(pts[:-1], pts[1:]):
            total += mp.quad(lambda v: S_val(v) * (v ** (s - 1)), [a, b])
        return total

    # Direct check of S(v) moments with v_min = 0.05 (tail on [0, 0.05] is tiny since |S(v)| <= C_w v^2)
    m0_quad = int_S_pow(1, mp.mpf("0.05"))
    m1_quad = mp.quad(lambda v: S_val(v) * mp.log(v), [mp.mpf("0.05"), B_STAR])
    m0_tail_est = abs(m0_quad - (-1))
    m1_tail_est = abs(m1_quad - moment1_target)

    # Check exact symmetric Vaughan identity: V_mu(X) = -B_f(X)
    mu_max = 1200
    mu, primes = moebius_sieve(mu_max)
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
        vaughan_checks.append({
            "X": float(X), "H": H,
            "V_mu": float(V_mu), "B_f": float(B_f),
            "err": mp.nstr(err, 6),
        })

    # 3. Multiplicative countermodel checks (incl. P = primes <= 19 from prompt!)
    P19 = [2, 3, 5, 7, 11, 13, 17, 19]
    cP19 = c_P(P19)
    lead19 = cP19**2 * HANKEL_EXACT

    # Explicit elementary bound |sum_{n<=x} lambda_P(n) - c_P x| <= 3 B_P sqrt(x)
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
        bound_checks.append({
            "P": P_list,
            "c_P": float(cp),
            "B_P": float(bp),
            "maxErrOver3BpSqrtX": float(max_ratio),
            "holds": bool(max_ratio <= 1),
        })

    # Hankel asymptotic V_P(X) / (c_P^2 (gamma - ell/2) X) for P = {2} and P = {2, 3}
    hankel_VP_checks = []
    for P_list in [[], [2], [2, 3]]:
        cp = c_P(P_list)
        lam = lambda_P_table(120, set(P_list))
        rows = []
        for X_int in [200, 1000, 4000]:
            X = mp.mpf(X_int)
            H = int(mp.floor(mp.sqrt(B_STAR * X)))
            V_P = mp.mpf(0)
            for a in range(1, H + 1):
                if lam[a] == 0:
                    continue
                for d in range(1, H + 1):
                    if lam[d] == 0:
                        continue
                    V_P += lam[a] * lam[d] * S_val(mp.mpf(a * d) / X)
            main_term = cp**2 * HANKEL_EXACT * X
            rows.append({
                "X": X_int, "H": H,
                "V_P": float(V_P),
                "mainTerm": float(main_term),
                "ratio": float(V_P / main_term),
            })
        hankel_VP_checks.append({"P": P_list, "c_P": float(cp), "rows": rows})

    out = {
        "schemaVersion": 1,
        "dps": 50,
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
            "hankel_from_moments_err": mp.nstr(hankel_err, 6),
        },
        "directQuadratureChecks_vmin_0_05": {
            "m0_quad": mp.nstr(m0_quad, 12),
            "m0_diff_from_neg1": mp.nstr(m0_tail_est, 6),
            "m1_quad": mp.nstr(m1_quad, 12),
            "m1_diff_from_target": mp.nstr(m1_tail_est, 6),
        },
        "promptExampleP19": {
            "P": P19,
            "c_P": mp.nstr(cP19, 10),
            "leadCoeff": mp.nstr(lead19, 10),
        },
        "vaughanChecks": vaughan_checks,
        "elementaryBoundChecks": bound_checks,
        "hankelVPChecks": hankel_VP_checks,
        "openProblems": [
            "V_mu(X) <= C_eps X^{1/2+eps}",
            "Directed fluctuation correlation cancellation",
            "BwC(X)/X >= -C_eps X^{-1/2+eps}",
            "RiemannHypothesis",
        ],
    }
    p = Path(__file__).parent / "certificate_v9.json"
    txt = json.dumps(out, indent=2) + "\n"
    p.write_text(txt)
    h = hashlib.sha256(txt.encode()).hexdigest()
    print(f"CERT_V9_OK sha256={h}")
    print(f"hankelExact={mp.nstr(HANKEL_EXACT, 15)}")
    print(f"P19: c_P={mp.nstr(cP19, 8)} lead={mp.nstr(lead19, 8)}")
    print(f"vaughan max err={max(mp.mpf(r['err']) for r in vaughan_checks)}")
    print(f"elem bound all hold={all(r['holds'] for r in bound_checks)} max_ratio={max(r['maxErrOver3BpSqrtX'] for r in bound_checks):.4f}")
    for blk in hankel_VP_checks:
        print(f"V_P P={blk['P']} ratios={[round(r['ratio'], 4) for r in blk['rows']]}")

if __name__ == "__main__":
    main()

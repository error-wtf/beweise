#!/usr/bin/env python3
"""Independent numeric & negative-control verification for RH Revision 8 audit fixes.

Checks (50 dps mpmath, ZERO fitting):
1. Defect V8-1 regression test X = 101.3, d = 100:
   - Exact I_d = -sum_{j>=1} phi'(jd/X) = 0
   - Naive formula WITHOUT jumps fails (RHS ≈ 1.52029)
   - Repaired Stieltjes formula WITH all 5 knot jumps holds to < 1e-46
   - Mutant dropping any single knot jump fails!
2. Priorität 1 exact arithmetic bridge: B_w(X) = sum_{d<=floor(X)} mu(d) I_d(X) = sum_n mu(n) phi'(n/X)
   for X = 20.5, 50.7, 101.3, 250.4, 1000.2.
3. Analytic constant C_w = (d^-4 + 6d^-3 + 11d^-2 + 6d^-1)/(48 a_*^3) and tighter Poisson bound
   (zeta(3) / (4 pi^3)) * TV(w') * (d/X)^2.
4. Priorität 6: E_w(s) = W(s) / s and concrete Mellin identity for W_sm(y) = y phi'(y).
"""
import hashlib
import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
A = mp.mpf(6) / 5
B = mp.mpf(3) / 2
C = mp.mpf(15) / 8
ell = mp.log(mp.mpf(5) / 4)
delta = ell / 8
a_star = B * mp.exp(-4 * delta)
knots = [B * mp.exp(-4 * delta + 2 * j * delta) for j in range(5)]
binom4 = [1, -4, 6, -4, 1]
jumps = [binom4[j] / ((2 * delta) ** 4 * knots[j] ** 3) for j in range(5)]
Cw = (delta ** (-4) + 6 * delta ** (-3) + 11 * delta ** (-2) + 6 * delta ** (-1)) / (48 * a_star ** 3)

def moebius_sieve(N):
    mu = [0] * (N + 1)
    mu[1] = 1
    primes = []
    spf = [0] * (N + 1)
    for i in range(2, N + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if p * i > N:
                break
            spf[p * i] = p
            if i % p == 0:
                mu[p * i] = 0
                break
            mu[p * i] = -mu[i]
    return mu

def b3(k, u):
    s = -1 if u < 0 else 1
    x = abs(u)
    if k == 0:
        if x <= 1: return (4 - 6 * x**2 + 3 * x**3) / 6
        if x <= 2: return (2 - x)**3 / 6
        return mp.mpf(0)
    if k == 1:
        if x <= 1: return s * (-12 * x + 9 * x**2) / 6
        if x <= 2: return s * (-3 * (2 - x)**2) / 6
        return mp.mpf(0)
    if k == 2:
        if x <= 1: return (-12 + 18 * x) / 6
        if x <= 2: return (6 * (2 - x)) / 6
        return mp.mpf(0)
    if x < 1: return s * 3
    if x < 2: return -s
    return mp.mpf(0)

def psi_d(k, y):
    s = 2 * delta
    return b3(k, y / s) / s ** (k + 1)

def phi_d1(v):
    return psi_d(1, mp.log(v / B)) / v if v > 0 else mp.mpf(0)

def phi_d2(v):
    if v <= 0: return mp.mpf(0)
    y = mp.log(v / B)
    return (psi_d(2, y) - psi_d(1, y)) / v**2

def phi_d3_reg(v):
    y = mp.log(v / B)
    return (psi_d(3, y) - 3 * psi_d(2, y) + 2 * psi_d(1, y)) / v**3

def w_d2_reg(v):
    y = mp.log(v / B)
    return (-6 * psi_d(3, y) + 11 * psi_d(2, y) - 6 * psi_d(1, y)) / v**4

def primP(x):
    r = x - mp.floor(x)
    return -r * (1 - r) * (1 - 2 * r) / 12

def seg_int(f, a, b, step):
    k0 = int(mp.floor(a / step)) + 1
    k1 = int(mp.ceil(b / step)) - 1
    pts = [a] + [k * step for k in range(k0, k1 + 1) if a < k * step < b] + [b]
    return sum(mp.quad(f, [pts[i], pts[i + 1]]) for i in range(len(pts) - 1))

def exact_Id(X, d):
    lo = max(1, int(mp.floor(A * X / d)))
    hi = int(mp.ceil(C * X / d)) + 1
    return -sum(phi_d1(j * d / X) for j in range(lo, hi))

def stieltjes_Id(X, d, drop_jump=None):
    step = mp.mpf(d) / X
    reg = sum(seg_int(lambda v: w_d2_reg(v) * primP(v * X / d), knots[j], knots[j + 1], step) for j in range(4))
    js = sum(jumps[j] * primP(knots[j] * X / d) for j in range(5) if j != drop_jump)
    return (d / X) ** 2 * (reg + js)

def naive_Id(X, d):
    step = mp.mpf(d) / X
    return (d / X) ** 2 * sum(seg_int(lambda v: phi_d3_reg(v) * primP(v * X / d), knots[j], knots[j + 1], step) for j in range(4))

def main():
    # 1. Defect V8-1 regression & single-jump mutants at X = 101.3, d = 100
    X0, d0 = mp.mpf("101.3"), 100
    id0 = exact_Id(X0, d0)
    st0 = stieltjes_Id(X0, d0)
    nv0 = naive_Id(X0, d0)
    err0 = abs(id0 - st0)
    assert id0 == 0, f"Expected I_d = 0 at (101.3, 100), got {id0}"
    assert abs(nv0) > 1.5, f"Expected naive formula failure > 1.5, got {nv0}"
    assert err0 < mp.mpf("1e-45"), f"Stieltjes err too large: {err0}"
    mutant_errs = [float(abs(id0 - stieltjes_Id(X0, d0, drop_jump=j))) for j in range(5)]
    assert all(e > 1e-3 for e in mutant_errs), f"Drop-jump mutant did not fail clearly: {mutant_errs}"

    # Additional (X, d) pairs + Poisson bound check
    pairs = [(mp.mpf("101.3"), 100), (mp.mpf("101.3"), 10), (mp.mpf("101.3"), 1), (mp.mpf("50.7"), 3), (mp.mpf("200.1"), 37)]
    stieltjes_rows = []
    tv_bound = 48 * Cw
    pois_Cw = (mp.zeta(3) / (4 * mp.pi**3)) * tv_bound
    for X, d in pairs:
        ex = exact_Id(X, d)
        st = stieltjes_Id(X, d)
        nv = naive_Id(X, d)
        err = abs(ex - st)
        ratio = abs(ex) / ((d / X) ** 2)
        assert err < mp.mpf("1e-45")
        assert ratio <= pois_Cw and ratio <= Cw
        stieltjes_rows.append({
            "X": float(X), "d": d, "Id": mp.nstr(ex, 16),
            "stieltjesErr": mp.nstr(err, 4), "naive": mp.nstr(nv, 8),
            "ratio": float(ratio), "leCw": bool(ratio <= Cw), "lePoissonCw": bool(ratio <= pois_Cw),
        })

    # 2. Priorität 1 exact arithmetic bridge
    mu = moebius_sieve(2000)
    bridge_rows = []
    for X in [mp.mpf("20.5"), mp.mpf("50.7"), mp.mpf("101.3"), mp.mpf("250.4"), mp.mpf("1000.2")]:
        H = int(mp.floor(X))
        lhs = sum(mu[d] * exact_Id(X, d) for d in range(1, H + 1))
        lo = max(1, int(mp.floor(A * X)))
        hi = int(mp.ceil(C * X)) + 1
        rhs = sum(mu[n] * phi_d1(n / X) for n in range(lo, hi))
        err = abs(lhs - rhs)
        assert err < mp.mpf("1e-44"), f"Bridge mismatch at X={X}: {err}"
        bridge_rows.append({"X": float(X), "H": H, "BwC": mp.nstr(lhs, 16), "err": mp.nstr(err, 4)})

    # 3. Priorität 6: E_w(s) = W(s)/s and concrete Mellin identity
    s_test = mp.mpc("0.75", "3.2")
    W_s = sum(mp.quad(lambda v: phi_d2(v) * v**s_test, [knots[j], knots[j + 1]]) for j in range(4))
    Ew_s = sum(mp.quad(lambda v: phi_d2(v) * v**s_test * mp.quad(lambda y: y**(-s_test - 1), [1, v]), [knots[j], knots[j + 1]]) for j in range(4))
    ew_err = abs(Ew_s - W_s / s_test)
    assert ew_err < mp.mpf("1e-40")

    z_test = mp.mpc("-0.25", "14.134725")
    m_int = sum(mp.quad(lambda y: y * phi_d1(y) * y**(z_test - 1), [knots[j], knots[j + 1]]) for j in range(4))
    m_cls = -z_test * B**z_test * (mp.sinh(delta * z_test) / (delta * z_test))**4
    m_err = abs(m_int - m_cls)
    assert m_err < mp.mpf("1e-40")

    out = {
        "schemaVersion": 1,
        "dps": 50,
        "analyticCw": float(Cw),
        "poissonCw": float(pois_Cw),
        "v8_1_regression": {
            "X": 101.3, "d": 100, "exactId": 0.0,
            "naiveWithoutJumps": float(nv0),
            "repairedStieltjesErr": mp.nstr(err0, 4),
            "singleJumpMutantErrors": mutant_errs,
            "allMutantsDetected": True,
        },
        "stieltjesChecks": stieltjes_rows,
        "bridgeChecks": bridge_rows,
        "ewIdentityErr": mp.nstr(ew_err, 4),
        "mellinWsmErr": mp.nstr(m_err, 4),
        "openProblems": ["BwC(X)/X >= -C_eps X^{-1/2+eps}", "T_*(X) >= -C_eps X^{-1/2+eps}", "R_inf(X) <= C_eps X^{1/2+eps}", "RiemannHypothesis"],
    }
    p = Path(__file__).parent / "certificate_v8_audit_fixes.json"
    txt = json.dumps(out, indent=2) + "\n"
    p.write_text(txt, encoding="utf-8")
    print(f"CERT_V8_AUDIT_FIXES_OK sha256={hashlib.sha256(txt.encode()).hexdigest()}")
    print(f"v8_1: exact=0 naive={float(nv0):.5f} stieltjes_err={mp.nstr(err0, 3)} mutants={[round(x, 4) for x in mutant_errs]}")
    print(f"bridge max err={max(mp.mpf(r['err']) for r in bridge_rows)} ew_err={mp.nstr(ew_err, 3)} mellin_err={mp.nstr(m_err, 3)}")

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact int/Fraction/Q(sqrt(3)) verification & hard gates for Revision 11 (B4):
1. expCoeffVal(p, k) = -k + s_p(k)/(p-1), step formula, and strict monotonicity a_{k+1} < a_k
   for odd primes p in {3, 5, 13, 19, 23, 29, 31}, k in [0, 80].
2. Sharpness counterexample p = 2: expCoeffVal(2, 1) == expCoeffVal(2, 0) == 0.
3. Exact formal power-series test over Q(sqrt(3)) with p = 3, kappa = sqrt(3)/3 (v_3(kappa) = -1/2 = -1 + 1/(3-1)),
   pi = 3 (v_3(pi) = 1):
   - j = 0, unit V(0) = 1, k = 0..5 (n up to 20): exact coeff valuation and jet valuation
   - j = 2, ord_X V = 2, unit [X^2] V = 5, k = 0..4 (n up to 18): exact coeff valuation and jet valuation
   - rescaling test Theta(X) = theta(varpi X) with varpi = sqrt(3) (v_3(varpi) = 1/2)
   - negative control: non-unit V(0) = 3 strictly exceeds expCoeffVal (unit hypothesis is necessary)
4. Exact closed-form check for inert prime p = 19 (for d = 9239), j = 0, k = 10, n = 200.
5. Hybrid parameter check for Q = 18480, d = 9239: Q | 2(d+1), not Q | (d+1), 9239^2 = 1 mod Q, d = 7 mod 8.

Hard pass/fail gates: ANY violation exits nonzero; CERT_B4_OK is printed ONLY after all gates pass.
NOTE: Exact regression checks only, NOT formal proofs.
"""
import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def v_p_int(p: int, n: int) -> int:
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def v_p_rat(p: int, q: Fraction):
    if q == 0:
        return None  # +inf
    return Fraction(v_p_int(p, q.numerator) - v_p_int(p, q.denominator), 1)


def sum_digits(p: int, n: int) -> int:
    s = 0
    while n > 0:
        s += n % p
        n //= p
    return s


def exp_coeff_val(p: int, k: int) -> Fraction:
    return Fraction(-k, 1) + Fraction(sum_digits(p, k), p - 1)


# Exact Q(sqrt(3)) arithmetic: (a, b) represents a + b*sqrt(3), v_3(a + b*sqrt(3)) = min(v_3(a), v_3(b) + 1/2)
Q3_ZERO = (Fraction(0), Fraction(0))
Q3_ONE = (Fraction(1), Fraction(0))


def q3_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q3_mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q3_scale(c: Fraction, x):
    return (c * x[0], c * x[1])


def q3_v3(x):
    va = v_p_rat(3, x[0])
    vb = v_p_rat(3, x[1])
    if vb is not None:
        vb = vb + Fraction(1, 2)
    if va is None:
        return vb
    if vb is None:
        return va
    # Since v_3(a) in Z and v_3(b) + 1/2 in Z + 1/2, they are ALWAYS distinct!
    assert va != vb
    return va if va < vb else vb


def ps_mul(A, B, N):
    out = [Q3_ZERO] * (N + 1)
    for i in range(N + 1):
        if A[i] == Q3_ZERO:
            continue
        for j in range(N + 1 - i):
            if B[j] == Q3_ZERO:
                continue
            out[i + j] = q3_add(out[i + j], q3_mul(A[i], B[j]))
    return out


def ps_exp(F, N):
    assert F[0] == Q3_ZERO
    out = [Q3_ZERO] * (N + 1)
    cur = [Q3_ZERO] * (N + 1)
    cur[0] = Q3_ONE
    fact = 1
    for r in range(N + 1):
        if r > 0:
            cur = ps_mul(cur, F, N)
            fact *= r
        inv_f = Fraction(1, fact)
        for i in range(N + 1):
            if cur[i] != Q3_ZERO:
                out[i] = q3_add(out[i], q3_scale(inv_f, cur[i]))
    return out


def ps_add(A, B):
    return [q3_add(a, b) for a, b in zip(A, B)]


def ps_from_ints(coeffs, N):
    out = [Q3_ZERO] * (N + 1)
    for i, c in enumerate(coeffs):
        if i <= N:
            out[i] = (Fraction(c), Fraction(0))
    return out


def ps_smul(s, A):
    return [q3_mul(s, a) for a in A]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "certificate_b4.json")
    ap.add_argument("--expected-sha256", type=str, default=None)
    args = ap.parse_args()

    # 1. Strict monotonicity and step identity for odd primes
    odd_primes = [3, 5, 13, 19, 23, 29, 31]
    step_checks = 0
    for p in odd_primes:
        require(is_prime(p) and p > 2, f"Expected odd prime, got {p}")
        for k in range(80):
            a0 = exp_coeff_val(p, k)
            a1 = exp_coeff_val(p, k + 1)
            expected_step = Fraction(-1, 1) + Fraction(1, p - 1) - Fraction(v_p_int(p, k + 1), 1)
            require(a1 - a0 == expected_step, f"Step mismatch at p={p}, k={k}")
            require(a1 < a0, f"Not strictly decreasing at p={p}, k={k}")
            step_checks += 1

    # 2. Sharpness check at p = 2
    require(exp_coeff_val(2, 1) == Fraction(0) and exp_coeff_val(2, 0) == Fraction(0),
            "p=2 sharpness counterexample failed")

    # 3. Exact formal power-series checks over Q(sqrt(3)) (p = 3)
    kappa = (Fraction(0), Fraction(1, 3))  # sqrt(3)/3 -> v_3(kappa) = 1/2 - 1 = -1/2
    require(q3_v3(kappa) == Fraction(-1, 2), "kappa valuation mismatch")
    pi_el = (Fraction(3), Fraction(0))
    require(q3_v3(pi_el) == Fraction(1, 1), "pi valuation mismatch")

    # Case A: j = 0, unit V(0) = 1, k = 0..5 (n up to 20)
    NA = 20
    VA = ps_from_ints([1, 3, 2], NA)
    HA = ps_from_ints([0, 0, 0, 0, 2, 0, 5, 3], NA)
    RA = ps_from_ints([0, 1, 4, 3], NA)
    psiA = ps_add(HA, ps_smul(pi_el, RA))
    ThetaA = ps_mul(VA, ps_exp(ps_smul(kappa, psiA), NA), NA)
    # Also check factorization Theta = (V * exp(kappa * pi * R)) * exp(kappa * H)
    ThetaA_fac = ps_mul(ps_mul(VA, ps_exp(ps_smul(q3_mul(kappa, pi_el), RA), NA), NA),
                        ps_exp(ps_smul(kappa, HA), NA), NA)
    require(ThetaA == ThetaA_fac, "Case A factorization mismatch")

    caseA_vals = {}
    for k in range(6):
        n = 0 + k * 4
        vc = q3_v3(ThetaA[n])
        expected_vc = exp_coeff_val(3, k)
        require(vc == expected_vc, f"Case A k={k}: v_3(coeff {n}) = {vc} != {expected_vc}")
        jet = q3_scale(Fraction(math.factorial(n)), ThetaA[n])
        vj = q3_v3(jet)
        expected_vj = Fraction(2 * k + sum_digits(3, k) - sum_digits(3, n), 2)
        require(vj == expected_vj, f"Case A k={k}: v_3(J_{n}) = {vj} != {expected_vj}")
        caseA_vals[str(k)] = {"n": n, "coeffVal": str(vc), "jetVal": str(vj)}

    # Case B: j = 2, ord_X V = 2, unit [X^2] V = 5, k = 0..4 (n up to 18)
    NB = 18
    VB = ps_from_ints([0, 0, 5, 3, 7], NB)
    HB = ps_from_ints([0, 0, 0, 0, 4, 3], NB)
    RB = ps_from_ints([0, 2, 1], NB)
    ThetaB = ps_mul(VB, ps_exp(ps_smul(kappa, ps_add(HB, ps_smul(pi_el, RB))), NB), NB)
    caseB_vals = {}
    for k in range(5):
        n = 2 + k * 4
        vc = q3_v3(ThetaB[n])
        expected_vc = exp_coeff_val(3, k)
        require(vc == expected_vc, f"Case B k={k}: v_3(coeff {n}) = {vc} != {expected_vc}")
        jet = q3_scale(Fraction(math.factorial(n)), ThetaB[n])
        vj = q3_v3(jet)
        expected_vj = Fraction(2 + 2 * k + sum_digits(3, k) - sum_digits(3, n), 2)
        require(vj == expected_vj, f"Case B k={k}: v_3(J_{n}) = {vj} != {expected_vj}")
        caseB_vals[str(k)] = {"n": n, "coeffVal": str(vc), "jetVal": str(vj)}

    # Rescaling check: ThetaA(X) = theta(varpi X) with varpi = sqrt(3) (v_3(varpi) = 1/2)
    varpi = (Fraction(0), Fraction(1))  # sqrt(3)
    inv_varpi = (Fraction(0), Fraction(1, 3))  # 1/sqrt(3)
    pow_inv = Q3_ONE
    rescaled_ok = True
    for n in range(NA + 1):
        theta_n = q3_mul(pow_inv, ThetaA[n])
        if n % 4 == 0:
            k = n // 4
            jet_Theta = q3_scale(Fraction(math.factorial(n)), ThetaA[n])
            jet_theta = q3_scale(Fraction(math.factorial(n)), theta_n)
            require(q3_v3(jet_theta) == q3_v3(jet_Theta) - Fraction(n, 2),
                    f"Rescaling mismatch at n={n}")
        pow_inv = q3_mul(pow_inv, inv_varpi)

    # Negative control: non-unit V_bad = 3 + 3X (v_3(V_bad(0)) = 1 > 0)
    V_bad = ps_from_ints([3, 3], NA)
    Theta_bad = ps_mul(V_bad, ps_exp(ps_smul(kappa, psiA), NA), NA)
    for k in range(6):
        n = k * 4
        require(q3_v3(Theta_bad[n]) == exp_coeff_val(3, k) + 1,
                f"Negative control shift mismatch at k={k}")

    # 4. Exact inert prime p = 19 (for d = 9239), j = 0, k = 10, n = 200
    d = 9239
    p_ex, k_ex = 19, 10
    n_ex = k_ex * (p_ex + 1)
    require(is_prime(p_ex) and pow(p_ex, (d - 1) // 2, d) == d - 1, "19 must be inert for d=9239")
    s_k = sum_digits(p_ex, k_ex)
    s_n = sum_digits(p_ex, n_ex)
    c_ex = exp_coeff_val(p_ex, k_ex)
    j_ex = Fraction(2 * k_ex + s_k - s_n, p_ex - 1)
    require(n_ex == 200 and s_k == 10 and s_n == 20, "p=19 digit sums mismatch")
    require(c_ex == Fraction(-85, 9) and j_ex == Fraction(5, 9), "p=19 exact vals mismatch")

    # 5. Hybrid parameter compatibility check Q = 18480, d = 9239
    Q = 18480
    require(is_prime(d), "d must be prime")
    require(Q % 18480 == 0, "18480 | Q failed")
    require((2 * (d + 1)) % Q == 0 and (d + 1) % Q != 0, "Q | 2(d+1) & not Q | (d+1) failed")
    require((9239 * 9239) % Q == 1 and d % 8 == 7 and math.gcd(Q, d) == 1, "unit/mod8/coprime failed")

    out = {
        "schemaVersion": 1,
        "revision": "11-B4",
        "note": "Exact int/Fraction/Q(sqrt(3)) regression checks only; NOT formal proofs.",
        "oddPrimesChecked": odd_primes,
        "strictAntiStepChecks": step_checks,
        "p2SharpnessEqual": True,
        "qSqrt3CaseA_j0": caseA_vals,
        "qSqrt3CaseB_j2": caseB_vals,
        "rescalingCheckPassed": rescaled_ok,
        "nonUnitNegativeControlShift": 1,
        "inertExample_p19_k10": {
            "d": d, "p": p_ex, "k": k_ex, "n": n_ex,
            "s_p_k": s_k, "s_p_n": s_n,
            "coeffVal": str(c_ex), "jetVal": str(j_ex),
        },
        "hybridParameters18480": {
            "Q": Q, "d": d,
            "twoMulDAddOneDivByQ": True,
            "dAddOneNotDivByQ": True,
            "unitSqEqOne": True,
            "dMod8": d % 8,
            "coprime": True,
        },
        "allGatesPassed": True,
        "scopeWarning": "Exact 1D Theta-jet theorem requires explicit unit leading coefficient v_p([X^j]V)=0; multidimensional pairings, HeightLe (6 B0 - dirCost), and standalone RH remain strictly OPEN.",
    }

    txt = json.dumps(out, indent=2) + "\n"
    h = hashlib.sha256(txt.encode()).hexdigest()
    if args.expected_sha256 is not None:
        require(h == args.expected_sha256,
                f"certificate sha256 mismatch: got {h}, expected {args.expected_sha256}")
    args.out.write_text(txt)
    print(f"CERT_B4_OK sha256={h}")


if __name__ == "__main__":
    main()

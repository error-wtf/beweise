#!/usr/bin/env python3
"""Exact Fraction + 50-dps verification & hard numerical gates for Revision 11 (B1):
- Exact rational product formula: log|q| + sum_p log|q|_p = 0
- Signed rational family height h(y) = -sum_p v_p(y_p) log p and optimal multiplier H_*
- Negative-height witness: y_2 = 8, y_3 = 9 => h(y) = -log 72, H_* = 1/72
- Exact basis-independent volume ratio det G_1(W) / det G_2(W) = Z(1) / Z(2)
- Exact Kronecker chain volume factorization Z(bigotimes A_j) = prod Z(A_j)^{D / d_j}
- Exact rational TwistedLattice lemma: 0 <= c + 2*delta + n'*(b_short + b_denom) + b_volume
  on a nontrivial non-diagonal rational lattice example (exact Fraction arithmetic!)
- Anti-circularity scaling test: Theta_1 = I_D, Theta_{p0} = p0^{-k} I_D => 2*delta + b_volume = 0
- General scalar rescaling invariance test: Theta_p -> t * Theta_p, C -> t^{-1} * C

Hard pass/fail gates: ANY violation exits nonzero; CERT_B1_OK is printed ONLY after all gates pass.
NOTE: Numerical/exact checks are regression/illustration checks, NOT formal proofs.
"""
import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
TOL_LOG = mp.mpf("1e-45")


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def v_p_int(p: int, n: int) -> int:
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def v_p_rat(p: int, q: Fraction) -> int:
    assert q != 0
    return v_p_int(p, q.numerator) - v_p_int(p, q.denominator)


def prime_factors(n: int) -> set:
    n = abs(n)
    s = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            s.add(d)
            n //= d
        d += 1
    if n > 1:
        s.add(n)
    return s


def det_frac(M):
    """Exact determinant of an n x n matrix of Fractions via Gaussian elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        pv = A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                fac = A[r][i] / pv
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return det


def matmul_frac(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def transpose_frac(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def kron_frac(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = []
    for ia in range(ma):
        for ib in range(mb):
            row = []
            for ja in range(na):
                for jb in range(nb):
                    row.append(A[ia][ja] * B[ib][jb])
            out.append(row)
    return out


def gram_frac(T):
    return matmul_frac(transpose_frac(T), T)


def Z_frac(T):
    return det_frac(gram_frac(T))


def eye_frac(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def scale_frac(s, M):
    return [[s * x for x in row] for row in M]


def is_p_integral(p: int, q: Fraction) -> bool:
    return q == 0 or v_p_rat(p, q) >= 0


def family_height(y_dict: dict) -> mp.mpf:
    total = mp.mpf(0)
    for p, q in y_dict.items():
        total -= v_p_rat(p, q) * mp.log(p)
    return total


def opt_mult(y_dict: dict) -> Fraction:
    H = Fraction(1)
    for p, q in y_dict.items():
        vp = v_p_rat(p, q)
        if vp > 0:
            H *= Fraction(1, p ** vp)
        elif vp < 0:
            H *= Fraction(p ** (-vp), 1)
    return H


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "certificate_b1.json")
    ap.add_argument("--expected-sha256", type=str, default=None)
    args = ap.parse_args()

    # 1. Exact rational product formula
    pf_samples = [Fraction(1), Fraction(72), Fraction(-35, 12), Fraction(1001, 256), Fraction(1, 2310)]
    pf_max_err = mp.mpf(0)
    for q in pf_samples:
        ps = prime_factors(q.numerator) | prime_factors(q.denominator)
        lhs = mp.log(abs(mp.mpf(q.numerator) / mp.mpf(q.denominator)))
        rhs = sum(-v_p_rat(p, q) * mp.log(p) for p in ps)
        err = abs(lhs + rhs)
        pf_max_err = max(pf_max_err, err)
        require(err < TOL_LOG, f"Product formula err {err} for q={q}")

    # 2. Signed family height & negative-height witness (y_2 = 8, y_3 = 9)
    y_neg = {2: Fraction(8), 3: Fraction(9), 5: Fraction(1)}
    h_neg = family_height(y_neg)
    H_star = opt_mult(y_neg)
    require(H_star == Fraction(1, 72), f"Expected H_* = 1/72, got {H_star}")
    require(abs(h_neg - (-mp.log(72))) < TOL_LOG, f"Expected h = -log 72, got {h_neg}")
    require(h_neg < 0, "Expected strictly negative family height")
    for p, q in y_neg.items():
        require(v_p_rat(p, H_star * q) == 0, f"Multiplier failed to neutralize p={p}")

    # Exact additivity check
    y_b = {2: Fraction(1, 4), 3: Fraction(27), 5: Fraction(25)}
    y_prod = {p: y_neg[p] * y_b[p] for p in y_neg}
    add_err = abs(family_height(y_prod) - (family_height(y_neg) + family_height(y_b)))
    require(add_err < TOL_LOG, f"Additivity err {add_err}")

    # 3. Basis-independent volume ratio & Kronecker chain volume factorization
    A1 = [[Fraction(1), Fraction(2)], [Fraction(0), Fraction(3)], [Fraction(1), Fraction(1)]]  # 3x2
    A2 = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(5)]]  # 2x2
    A3 = [[Fraction(1), Fraction(0), Fraction(2)], [Fraction(0), Fraction(1), Fraction(1)],
          [Fraction(2), Fraction(1), Fraction(0)], [Fraction(1), Fraction(1), Fraction(1)]]  # 4x3
    Z1, Z2, Z3 = Z_frac(A1), Z_frac(A2), Z_frac(A3)
    require(Z1 > 0 and Z2 > 0 and Z3 > 0, "Non-positive component Gram det")
    K12 = kron_frac(A1, A2)
    Z12 = Z_frac(K12)
    require(Z12 == (Z1 ** 2) * (Z2 ** 2), f"2-factor Kronecker mismatch: {Z12} vs {Z1**2 * Z2**2}")
    K123 = kron_frac(K12, A3)  # D = 2 * 2 * 3 = 12
    Z123 = Z_frac(K123)
    Z123_expected = (Z1 ** 6) * (Z2 ** 6) * (Z3 ** 4)
    require(Z123 == Z123_expected, f"3-factor Kronecker mismatch: {Z123} vs {Z123_expected}")
    for p in [2, 3, 5, 7, 11, 13]:
        lhs_v = v_p_rat(p, Z123)
        rhs_v = 6 * v_p_rat(p, Z1) + 6 * v_p_rat(p, Z2) + 4 * v_p_rat(p, Z3)
        require(lhs_v == rhs_v, f"Kronecker valuation mismatch at p={p}")

    # Basis-independence check on 2x2 rational basis W
    T1 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(1), Fraction(2)]]
    T2 = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)], [Fraction(0), Fraction(1)]]
    W = [[Fraction(3), Fraction(1)], [Fraction(2), Fraction(5)]]
    ratio_lhs = det_frac(matmul_frac(transpose_frac(W), matmul_frac(gram_frac(T1), W))) / \
                det_frac(matmul_frac(transpose_frac(W), matmul_frac(gram_frac(T2), W)))
    ratio_rhs = Z_frac(T1) / Z_frac(T2)
    require(ratio_lhs == ratio_rhs, f"Basis-independence failed: {ratio_lhs} vs {ratio_rhs}")

    # 4. Nontrivial RationalTwistedLattice verification (D = 3, n = 2, n' = 1)
    #    Theta_1 = I_3, Theta_2 = diag(1/2, 1/3, 1), Theta_3 = diag(1, 2, 1/3), Theta_p = I_3 elsewhere
    Y = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], [Fraction(1), Fraction(1)]]
    U = [[Fraction(0)], [Fraction(0)], [Fraction(1)]]
    W3 = [Y[i] + U[i] for i in range(3)]
    require(det_frac(W3) == 1, "Expected det(W3) = 1")
    Theta1 = eye_frac(3)
    Theta_p = {
        2: [[Fraction(1, 2), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1, 3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)]],
        3: [[Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(2), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1, 3)]],
    }
    C_p = {
        2: [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]],
        3: [[Fraction(1), Fraction(0)], [Fraction(-1), Fraction(3)]],
    }
    gamma_p = {2: Fraction(1), 3: Fraction(3)}
    # Check p-integrality of B_p = (Theta_p Y C_p, gamma_p Theta_p U)
    delta = mp.mpf(0)
    b_denom = mp.mpf(0)
    b_volume = mp.mpf(0)
    local_checks = {}
    G1W_det = det_frac(matmul_frac(transpose_frac(W3), matmul_frac(gram_frac(Theta1), W3)))
    for p in [2, 3]:
        Tp = Theta_p[p]
        Cp = C_p[p]
        gp = gamma_p[p]
        left_blk = matmul_frac(matmul_frac(Tp, Y), Cp)
        right_blk = scale_frac(gp, matmul_frac(Tp, U))
        Bp = [left_blk[i] + right_blk[i] for i in range(3)]
        for row in Bp:
            for val in row:
                require(is_p_integral(p, val), f"B_{p} not {p}-integral: {val}")
        rp = Z_frac(Theta1) / Z_frac(Tp)
        detC = det_frac(Cp)
        lhs_loc = v_p_rat(p, G1W_det)
        rhs_loc = -2 * v_p_rat(p, detC) - 2 * 1 * v_p_rat(p, gp) + v_p_rat(p, rp)
        require(lhs_loc >= rhs_loc, f"Local valuation ineq failed at p={p}: {lhs_loc} < {rhs_loc}")
        local_checks[str(p)] = {
            "v_p_det_G1W": lhs_loc,
            "rhs_bound": rhs_loc,
            "v_p_det_C": v_p_rat(p, detC),
            "v_p_gamma": v_p_rat(p, gp),
            "v_p_Z_ratio": v_p_rat(p, rp),
        }
        delta += v_p_rat(p, detC) * mp.log(p)
        b_denom += 2 * v_p_rat(p, gp) * mp.log(p)
        b_volume -= v_p_rat(p, rp) * mp.log(p)

    # Check global covolume_add_index_nonneg
    G1Y_det = det_frac(matmul_frac(transpose_frac(Y), matmul_frac(gram_frac(Theta1), Y)))
    u_norm_sq = sum(x[0] ** 2 for x in matmul_frac(Theta1, U))
    c_val = mp.log(mp.mpf(G1Y_det.numerator) / mp.mpf(G1Y_det.denominator))
    b_short = mp.log(mp.mpf(u_norm_sq.numerator) / mp.mpf(u_norm_sq.denominator))
    cov_slack = c_val + 2 * delta + 1 * (b_short + b_denom) + b_volume
    require(cov_slack >= -TOL_LOG, f"covolume_add_index_nonneg violated: {cov_slack}")

    # 5. Anti-circularity scaling cancellation: Theta_1 = I_D, Theta_{p0} = p0^{-k} I_D
    D_sc, p0_sc, k_sc = 4, 5, 3
    T_sc = scale_frac(Fraction(1, p0_sc ** k_sc), eye_frac(D_sc))
    C_sc = scale_frac(Fraction(p0_sc ** k_sc), eye_frac(D_sc))
    Z_ratio_sc = Z_frac(eye_frac(D_sc)) / Z_frac(T_sc)
    require(Z_ratio_sc == Fraction(p0_sc ** (2 * k_sc * D_sc)), "Unexpected scaled Z ratio")
    b_vol_sc = -v_p_rat(p0_sc, Z_ratio_sc) * mp.log(p0_sc)
    delta_sc = v_p_rat(p0_sc, det_frac(C_sc)) * mp.log(p0_sc)
    cancel_sum = 2 * delta_sc + b_vol_sc
    require(abs(cancel_sum) < TOL_LOG, f"Scaling cancellation failed: {cancel_sum}")

    # General scalar rescaling invariance check on T2 with t = 7/3 at p = 3
    t_val = Fraction(7, 3)
    C_arb = [[Fraction(3), Fraction(1)], [Fraction(0), Fraction(1)]]
    lhs_inv = 2 * v_p_rat(3, det_frac(scale_frac(Fraction(1) / t_val, C_arb))) - \
              v_p_rat(3, Z_frac(T1) / Z_frac(scale_frac(t_val, T2)))
    rhs_inv = 2 * v_p_rat(3, det_frac(C_arb)) - v_p_rat(3, Z_frac(T1) / Z_frac(T2))
    require(lhs_inv == rhs_inv, f"Scalar rescaling invariance failed: {lhs_inv} vs {rhs_inv}")

    out = {
        "schemaVersion": 1,
        "revision": "11-B1",
        "dps": 50,
        "note": "Exact Fraction + 50-dps regression checks only; NOT formal proofs.",
        "productFormulaMaxErr": mp.nstr(pf_max_err, 6),
        "negativeHeightWitness": {
            "y_2": "8",
            "y_3": "9",
            "familyHeight": mp.nstr(h_neg, 25),
            "target_neg_log_72": mp.nstr(-mp.log(72), 25),
            "optMultiplier": str(H_star),
            "strictlyNegative": bool(h_neg < 0),
        },
        "kroneckerChainCheck": {
            "Z1": str(Z1),
            "Z2": str(Z2),
            "Z3": str(Z3),
            "Z123": str(Z123),
            "exactMatch": bool(Z123 == Z123_expected),
            "basisIndependenceRatio": str(ratio_lhs),
        },
        "twistedLatticeExample": {
            "D": 3, "n": 2, "nPrime": 1,
            "localChecks": local_checks,
            "c": mp.nstr(c_val, 20),
            "delta": mp.nstr(delta, 20),
            "bShort": mp.nstr(b_short, 20),
            "bDenom": mp.nstr(b_denom, 20),
            "bVolume": mp.nstr(b_volume, 20),
            "covolumeAddIndexSlack": mp.nstr(cov_slack, 20),
        },
        "scalarGainCancellation": {
            "D": D_sc, "p0": p0_sc, "k": k_sc,
            "ZRatio": str(Z_ratio_sc),
            "delta": mp.nstr(delta_sc, 20),
            "bVolume": mp.nstr(b_vol_sc, 20),
            "twoDeltaPlusBVolume": mp.nstr(cancel_sum, 6),
            "generalRescalingInvariantVal": lhs_inv,
        },
        "allGatesPassed": True,
        "openProblems": [
            "E1: Chain factorization of an own injective PTATG/arithmetic lift operator",
            "E2: Existence of regular arithmetically admissible twist families with small ratios",
            "E3: Quantitative one-lift volume height bound b_volume <= D(b + E - h) for own construction",
            "Standalone unconditional proof of RiemannHypothesis",
        ],
    }

    txt = json.dumps(out, indent=2) + "\n"
    h = hashlib.sha256(txt.encode()).hexdigest()
    if args.expected_sha256 is not None:
        require(h == args.expected_sha256,
                f"certificate sha256 mismatch: got {h}, expected {args.expected_sha256}")
    args.out.write_text(txt)
    print(f"CERT_B1_OK sha256={h}")


if __name__ == "__main__":
    main()

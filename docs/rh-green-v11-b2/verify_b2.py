#!/usr/bin/env python3
"""Exact Fraction/int + 50-dps verification & hard gates for Revision 11 (B2):
- Concrete injective graph lift A_d(t) = (I_r, t I_r, ..., t I_r)^T for d = 9239 (d = 9239 mod 18480)
  (Note: for explicit matrix construction we test d_small = 7 (7 == 3 mod 4) for full Kronecker matrix
   and d = 9239 for closed formulas, reciprocity, inert/split primes, Hensel lifting, and CRT!)
- Exact Bézout left inverse L * P = I_D
- Exact minimal denominator cost delta_p^{min} = D * v_p(B_xi)
- Exact local and global volume balance: log Z_1 + 2*delta + b_volume = D * sum_p v_p(N_{xi_p}) * log p
- Quadratic reciprocity (-d/p) = (p/d) for all odd primes p < 500, p != d
- Inert primes ((p/d) = -1): exhaustive non-divisibility + twist-independent local balance
- Split primes ((p/d) = +1): Hensel/Newton lift to p^5 + simultaneous CRT over 3 split primes

Hard pass/fail gates: ANY violation exits nonzero; CERT_B2_OK is printed ONLY after all gates pass.
NOTE: Exact/numeric checks are regression/illustration checks, NOT formal proofs.
"""
import argparse
import hashlib
import json
import math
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


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def egcd(a: int, b: int):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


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


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    if r == 0:
        return 0
    return 1 if r == 1 else -1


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


def prim_block(d: int, r: int, a: int, b: int):
    rows = []
    for blk in range(d + 1):
        val = b if blk == 0 else a
        for k in range(r):
            rows.append([val if j == k else 0 for j in range(r)])
    return rows


def left_inv_block(d: int, r: int, a: int, b: int):
    g, x, y = egcd(a, b)
    require(g == 1, f"Expected gcd({a}, {b}) = 1, got {g}")
    # x*a + y*b = 1 -> put y in block 0 (multiplies b), x in block 1 (multiplies a)
    mat = [[0 for _ in range((d + 1) * r)] for _ in range(r)]
    for i in range(r):
        mat[i][i] = y
        mat[i][r + i] = x
    return mat


def matmul_int(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def kron_int(A, B):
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


def eye_int(n: int):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def hensel_lift_neg_d(d: int, p: int, k: int) -> int:
    require(legendre(-d, p) == 1, f"-{d} not QR mod {p}")
    # find root r0 of r^2 == -d mod p
    r0 = None
    for x in range(1, p):
        if (x * x + d) % p == 0:
            r0 = x
            break
    require(r0 is not None, f"No root of x^2 + {d} mod {p}")
    a = pow(r0, -1, p)
    require((1 + d * a * a) % p == 0 and a % p != 0, "Base lift failed")
    for m in range(1, k):
        mod = p ** m
        q = (1 + d * a * a) // mod
        inv_2da = pow((2 * d * a) % p, -1, p)
        s = (-q * inv_2da) % p
        a = a + s * mod
        require((1 + d * a * a) % (mod * p) == 0, f"Hensel step failed at p^{m+1}")
    return a % (p ** k)


def crt_list(congs):
    x, M = 0, 1
    for a, m in congs:
        g, u, v = egcd(M, m)
        require(g == 1, f"Moduli not coprime: {M}, {m}")
        # x + M*t = a mod m -> t = (a - x)*u mod m
        t = ((a - x) * u) % m
        x = x + M * t
        M *= m
    return x, M


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "certificate_b2.json")
    ap.add_argument("--expected-sha256", type=str, default=None)
    args = ap.parse_args()

    d = 9239
    require(is_prime(d), "9239 must be prime")
    require(d % 18480 == 9239 and d % 4 == 3, "d mod condition failed")

    # 1. Explicit matrix check (d_mat = 7 = 3 mod 4, r = [2, 3], D = 6) for Kronecker + Bezout left inverse
    d_mat = 7
    a_m, b_m = [3, 5], [2, 3]
    r_m = [2, 3]
    D_m = 6
    P0 = prim_block(d_mat, r_m[0], a_m[0], b_m[0])
    P1 = prim_block(d_mat, r_m[1], a_m[1], b_m[1])
    L0 = left_inv_block(d_mat, r_m[0], a_m[0], b_m[0])
    L1 = left_inv_block(d_mat, r_m[1], a_m[1], b_m[1])
    P_chain = kron_int(P0, P1)
    L_chain = kron_int(L0, L1)
    LP = matmul_int(L_chain, P_chain)
    require(LP == eye_int(D_m), "L_chain * P_chain != I_6")
    # Check P_chain^T * P_chain = N_xi * I_6
    N_m = (b_m[0] ** 2 + d_mat * a_m[0] ** 2) * (b_m[1] ** 2 + d_mat * a_m[1] ** 2)
    B_m = b_m[0] * b_m[1]
    Pt = [[P_chain[i][j] for i in range(len(P_chain))] for j in range(D_m)]
    PtP = matmul_int(Pt, P_chain)
    expected_PtP = [[N_m if i == j else 0 for j in range(D_m)] for i in range(D_m)]
    require(PtP == expected_PtP, f"P^T P != N_m * I_6 (N_m={N_m})")

    # 2. Exact local and global volume balance for d = 9239, r = [2, 3], D = 6
    D = 6
    a1, b1 = [1, 2], [2, 3]
    B1 = b1[0] * b1[1]
    N1 = (b1[0] ** 2 + d * a1[0] ** 2) * (b1[1] ** 2 + d * a1[1] ** 2)
    Z1 = Fraction(N1, B1 ** 2) ** D

    # Twists at primes 2, 3, 5, 7, 11 (trivial = (a1, b1) elsewhere)
    twists = {
        2: ([3, 1], [4, 3]),
        3: ([2, 5], [1, 7]),
        5: ([1, 4], [2, 9]),
        7: ([6, 1], [5, 2]),
    }
    support_primes = sorted(prime_factors(N1) | prime_factors(B1) | set(twists.keys()))
    for ap_, bp_ in twists.values():
        Np_ = (bp_[0] ** 2 + d * ap_[0] ** 2) * (bp_[1] ** 2 + d * ap_[1] ** 2)
        Bp_ = bp_[0] * bp_[1]
        support_primes = sorted(set(support_primes) | prime_factors(Np_) | prime_factors(Bp_))

    delta = mp.mpf(0)
    b_volume = mp.mpf(0)
    rhs_sum = mp.mpf(0)
    for p in support_primes:
        ap_, bp_ = twists.get(p, (a1, b1))
        for aq, bq in zip(ap_, bp_):
            require(math.gcd(aq, bq) == 1 and bq > 0, f"Invalid reduced params ({aq}, {bq})")
        Bp = bp_[0] * bp_[1]
        Np = (bp_[0] ** 2 + d * ap_[0] ** 2) * (bp_[1] ** 2 + d * ap_[1] ** 2)
        Zp = Fraction(Np, Bp ** 2) ** D
        vp_B = v_p_int(p, Bp)
        vp_N = v_p_int(p, Np)
        vp_Z1 = v_p_rat(p, Z1)
        vp_ratio = v_p_rat(p, Z1 / Zp)
        lhs_loc = 2 * D * vp_B - vp_ratio
        rhs_loc = D * vp_N - vp_Z1
        require(lhs_loc == rhs_loc, f"Local balance mismatch at p={p}: {lhs_loc} != {rhs_loc}")
        delta += D * vp_B * mp.log(p)
        b_volume -= vp_ratio * mp.log(p)
        rhs_sum += D * vp_N * mp.log(p)

    log_Z1 = mp.log(mp.mpf(Z1.numerator) / mp.mpf(Z1.denominator))
    global_lhs = log_Z1 + 2 * delta + b_volume
    global_err = abs(global_lhs - rhs_sum)
    require(global_err < TOL_LOG, f"Global balance err {global_err}")
    require(global_lhs >= -TOL_LOG, f"Global balance negative: {global_lhs}")

    # 3. Quadratic reciprocity (-d/p) = (p/d) for odd primes p < 500, p != d
    odd_primes = [p for p in range(3, 500) if is_prime(p) and p != d]
    for p in odd_primes:
        require(legendre(-d, p) == legendre(p, d), f"Reciprocity failed at p={p}")

    # 4. Inert primes: exhaustive non-divisibility + twist-independent local balance
    inert_primes = [p for p in odd_primes if legendre(p, d) == -1][:5]
    split_primes = [p for p in odd_primes if legendre(p, d) == 1][:3]
    require(len(inert_primes) == 5 and len(split_primes) == 3, "Missing inert/split primes")

    for p in inert_primes:
        for aa in range(-20, 21):
            for bb in range(1, 21):
                if math.gcd(aa, bb) == 1:
                    require((bb * bb + d * aa * aa) % p != 0,
                            f"Inert prime {p} divided {bb}^2 + {d}*{aa}^2")
        # Twist-independence of 2*delta_p^{min}(xi) - v_p(Z1/Z_xi) = 2*D*v_p(B1)
        vp_B1 = v_p_int(p, B1)
        for ap_, bp_ in [([3, 1], [4, 3]), ([7, 11], [p, p * 2 + 1])]:
            for aq, bq in zip(ap_, bp_):
                require(math.gcd(aq, bq) == 1, "Twist not coprime")
            Bp = bp_[0] * bp_[1]
            Np = (bp_[0] ** 2 + d * ap_[0] ** 2) * (bp_[1] ** 2 + d * ap_[1] ** 2)
            Zp = Fraction(Np, Bp ** 2) ** D
            lhs_in = 2 * D * v_p_int(p, Bp) - v_p_rat(p, Z1 / Zp)
            require(lhs_in == 2 * D * vp_B1, f"Inert twist dependence at p={p}: {lhs_in} != {2*D*vp_B1}")

    # 5. Split primes: Hensel lift to order k = 5 + simultaneous CRT
    k_lift = 5
    congs = []
    hensel_witnesses = {}
    for p in split_primes:
        ap_k = hensel_lift_neg_d(d, p, k_lift)
        val_p = v_p_int(p, 1 + d * ap_k * ap_k)
        require(val_p >= k_lift, f"Hensel lift insufficient at p={p}: v={val_p}")
        congs.append((ap_k, p ** k_lift))
        hensel_witnesses[str(p)] = {"a": str(ap_k), "v_p_norm": val_p}

    a_crt, M_crt = crt_list(congs)
    crt_vals = {}
    for p in split_primes:
        vp_crt = v_p_int(p, 1 + d * a_crt * a_crt)
        require(vp_crt >= k_lift, f"CRT lift insufficient at p={p}: v={vp_crt}")
        crt_vals[str(p)] = vp_crt

    out = {
        "schemaVersion": 1,
        "revision": "11-B2",
        "dps": 50,
        "note": "Exact int/Fraction + 50-dps regression checks only; NOT formal proofs.",
        "d": d,
        "matrixCheck": {
            "d_mat": d_mat, "r": r_m, "D": D_m,
            "leftInverseIdentity": True,
            "gramExactMatch": True,
            "N_m": N_m, "B_m": B_m,
        },
        "volumeBalance": {
            "D": D,
            "logZ1": mp.nstr(log_Z1, 20),
            "delta": mp.nstr(delta, 20),
            "bVolume": mp.nstr(b_volume, 20),
            "globalLhs": mp.nstr(global_lhs, 20),
            "globalRhs": mp.nstr(rhs_sum, 20),
            "globalBalanceErr": mp.nstr(global_err, 6),
        },
        "reciprocityPrimesChecked": len(odd_primes),
        "inertPrimes": inert_primes,
        "splitPrimes": split_primes,
        "henselOrder": k_lift,
        "henselWitnesses": hensel_witnesses,
        "crtWitness": {"a": str(a_crt), "modulus": str(M_crt), "valuations": crt_vals},
        "allGatesPassed": True,
        "scopeWarning": "Inert-prime limitation holds for the quadratic graph-lift class A_d(t), NOT all PTATG lifts.",
    }

    txt = json.dumps(out, indent=2) + "\n"
    h = hashlib.sha256(txt.encode()).hexdigest()
    if args.expected_sha256 is not None:
        require(h == args.expected_sha256,
                f"certificate sha256 mismatch: got {h}, expected {args.expected_sha256}")
    args.out.write_text(txt)
    print(f"CERT_B2_OK sha256={h}")


if __name__ == "__main__":
    main()

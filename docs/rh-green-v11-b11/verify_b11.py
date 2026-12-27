#!/usr/bin/env python3
"""Exact algebraic verification and certificate generator for Revision 11 (B11).

Verifies with exact int / Fraction arithmetic (zero floats in gates):
1. Finite Euler operator factorization (B11.1) for P = {2, 3}, W(v) = v^2, B = 10, X = 12.
2. Hyperbolic largest-prime-factor split (B11.3) for R = 5/4, X = 32 (RX = 40, y = 6), W(v) = v.
3. Smooth Möbius prime-jump recursion (B11.4) for p = 5, B = 40, X = 32 and full recursion (B11.5) for y = 6.
4. Exact logarithmic moment polynomial identity (B11.7) at a = 1/10, gamma = 3/5, z = 1/2.
5. Exact geometric-series identity + remainder bound at ell = 10, t = 4, N = 4.
6. Finite-prefix exceptional-phase identity (B11.13) for P_0 = {2, 3}, tau = 0, n = 1..30.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAILED: {msg}", file=sys.stderr)
        sys.exit(1)


def mobius(n: int) -> int:
    if n == 1:
        return 1
    m = n
    cnt = 0
    d = 2
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0:
                return 0
            cnt += 1
        d += 1
    if m > 1:
        cnt += 1
    return -1 if cnt % 2 == 1 else 1


def largest_pf(n: int) -> int:
    if n <= 1:
        return 1
    m = n
    lp = 1
    d = 2
    while d * d <= m:
        while m % d == 0:
            lp = d
            m //= d
        d += 1
    if m > 1:
        lp = m
    return lp


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    parser.add_argument("--expected-sha256", default=None)
    args = parser.parse_args()

    # 1. Finite Euler operator factorization (B11.1) for P = {2, 3}, W(v) = v^2, B = 10, X = 12
    P = [2, 3]
    B1, X1 = 10, Fraction(12)
    def W1(v: Fraction) -> Fraction:
        return v * v
    def G(t: Fraction) -> Fraction:
        return sum(
            Fraction(mobius(b), b) * W1(Fraction(b) / t)
            for b in range(1, B1 + 1)
            if all(b % p != 0 for p in P)
        )
    lhs1 = Fraction(0)
    rhs1 = Fraction(0)
    for mask in range(1 << len(P)):
        a = 1
        cnt = 0
        for i, p in enumerate(P):
            if mask & (1 << i):
                a *= p
                cnt += 1
        lhs1 += Fraction((-1) ** cnt, a) * G(X1 / a)
        for b in range(1, B1 + 1):
            if all(b % p != 0 for p in P):
                rhs1 += Fraction(mobius(a * b), a * b) * W1(Fraction(a * b) / X1)
    require(lhs1 == rhs1, f"B11.1 mismatch: {lhs1} != {rhs1}")

    # 2. Hyperbolic largest-prime-factor split (B11.3) for R = 5/4, X = 32, RX = 40, y = isqrt(40) = 6
    R = Fraction(5, 4)
    X2 = Fraction(32)
    RX = int(R * X2)  # 40
    y = math.isqrt(RX)  # 6
    def W2(v: Fraction) -> Fraction:
        return v
    T_full = sum(Fraction(mobius(n), n) * W2(Fraction(n) / X2) for n in range(1, RX + 1))
    S_y = sum(Fraction(mobius(n), n) * W2(Fraction(n) / X2) for n in range(1, RX + 1) if largest_pf(n) <= y)
    large_primes = [p for p in range(y + 1, RX + 1) if largest_pf(p) == p]
    L_sub = sum(
        Fraction(1, p) * sum(Fraction(mobius(m), m) * W2(Fraction(m) / (X2 / p)) for m in range(1, RX // p + 1))
        for p in large_primes
    )
    require(T_full == S_y - L_sub, f"B11.3 mismatch: {T_full} != {S_y - L_sub}")

    # 3. Exact smooth Möbius prime jump (B11.4) & full recursion (B11.5)
    def S_smooth(B: int, X: Fraction, y_lim: int) -> Fraction:
        return sum(Fraction(mobius(n), n) * W2(Fraction(n) / X) for n in range(1, B + 1) if largest_pf(n) <= y_lim)
    jump_lhs = S_smooth(RX, X2, 5) - S_smooth(RX, X2, 4)
    jump_rhs = -Fraction(1, 5) * S_smooth(RX // 5, X2 / 5, 4)
    require(jump_lhs == jump_rhs, f"B11.4 mismatch at p=5: {jump_lhs} != {jump_rhs}")
    rec_rhs = W2(Fraction(1) / X2) - sum(
        Fraction(1, p) * S_smooth(RX // p, X2 / p, p - 1)
        for p in range(2, y + 1) if largest_pf(p) == p
    )
    require(S_smooth(RX, X2, y) == rec_rhs, f"B11.5 mismatch: {S_smooth(RX, X2, y)} != {rec_rhs}")

    # 4. Exact log-moment polynomial identity (B11.7)
    a, gamma, z = Fraction(1, 10), Fraction(3, 5), Fraction(1, 2)
    lhs4 = (-(a ** 4) * z - 2 * (a ** 5) * (z ** 2)) * (z - gamma * (z ** 2))
    rhs4 = -(a ** 4) * (z ** 2) + (a ** 4) * (gamma - 2 * a) * (z ** 3) + 2 * (a ** 5) * gamma * (z ** 4)
    require(lhs4 == rhs4, f"B11.7 mismatch: {lhs4} != {rhs4}")

    # 5. Exact geometric series remainder at ell = 10, t = 4, N = 4
    ell, t, N = Fraction(10), Fraction(4), 4
    gs_sum = sum((t ** j) / (ell ** (j + 1)) for j in range(N + 1))
    gs_rem = (t ** (N + 1)) / ((ell ** (N + 1)) * (ell - t))
    require(Fraction(1) / (ell - t) == gs_sum + gs_rem, "geom series identity failed")
    require(abs(gs_rem) <= 2 * (abs(t) ** (N + 1)) / (ell ** (N + 2)), "geom series bound failed")

    # 6. Finite-prefix exceptional-phase check (P_0 = {2, 3}, tau = 0, n = 1..30)
    P0 = {2, 3}
    for n in range(1, 31):
        mu = mobius(n)
        # distinct prime factors
        m, pf = n, []
        d = 2
        while d * d <= m:
            if m % d == 0:
                pf.append(d)
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            pf.append(m)
        zprod = 1
        for p in pf:
            zprod *= (1 if p in P0 else -1)
        rhs_pf = (mu * mu) * ((-1) ** sum(1 for p in pf if p in P0))
        require(mu * zprod == rhs_pf, f"finite prefix identity failed at n={n}")

    cert = {
        "revision": "v11-b11",
        "title": "Deterministic Moebius Orientation & Prime-Factor Separation",
        "b11_1_euler_P23": str(lhs1),
        "b11_3_T_full_RX40": str(T_full),
        "b11_3_S_y6": str(S_y),
        "b11_3_L_y6": str(-L_sub),
        "b11_4_jump_p5": str(jump_lhs),
        "b11_7_poly_val": str(lhs4),
        "geom_rem_ell10_t4_N4": str(gs_rem),
        "finite_prefix_checked": 30,
    }
    payload = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()

    if args.expected_sha256 is not None and digest != args.expected_sha256:
        print(f"CERT_SHA_MISMATCH: got={digest} expected={args.expected_sha256}", file=sys.stderr)
        sys.exit(1)

    pathlib.Path(args.out).write_bytes(payload)
    print(f"CERT_B11_OK sha256={digest}")


if __name__ == "__main__":
    main()

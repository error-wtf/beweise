#!/usr/bin/env python3
"""Exact algebraic verification and certificate generator for Revision 11 (B10).

Verifies with exact int / Fraction arithmetic (zero floats):
1. Prime-torus quadratic energy on P = {2, 3, 5}: sum_{S subset P} mu(n_S)^2 / n_S^2 = 13/9.
2. Exact squarefree indicator identity mu(n)^2 = sum_{d^2 | n} mu(d) for n = 1..60.
3. Exact squarefree count error bound |Q(x) - x * sum_{d<=sqrt(x)} mu(d)/d^2|^2 <= x for x = 1..100.
4. Exact k = 2 Dirichlet convolution Cauchy-Schwarz bound on S = {2, 3, 5, 6}, c_n = mu(n)/n.
5. Exact Markov concentration exponent for eps = 1/10, A = 2 (k = 20, delta = 2).
6. Exceptional phase z_p* = -1 sign check: mu(n) * prod_{p|n} (-1) = mu(n)^2 for n = 1..30.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from collections import defaultdict
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAILED: {msg}", file=sys.stderr)
        sys.exit(1)


def prime_factors_distinct(n: int) -> list[int]:
    out = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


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


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    parser.add_argument("--expected-sha256", default=None)
    args = parser.parse_args()

    # 1. Exact quadratic energy on P = {2, 3, 5}
    primes = [2, 3, 5]
    energy = Fraction(0)
    for mask in range(1 << len(primes)):
        n = 1
        for i, p in enumerate(primes):
            if mask & (1 << i):
                n *= p
        mu = mobius(n)
        energy += Fraction(mu * mu, n * n)
    expected_energy = Fraction(5, 4) * Fraction(10, 9) * Fraction(26, 25)
    require(energy == expected_energy == Fraction(13, 9), f"energy mismatch: {energy} != 13/9")

    # 2. Exact squarefree indicator identity for n = 1..60
    for n in range(1, 61):
        mu = mobius(n)
        rhs = sum(mobius(d) for d in range(1, math.isqrt(n) + 1) if n % (d * d) == 0)
        require(mu * mu == rhs, f"squarefree identity failed at n={n}: {mu*mu} != {rhs}")

    # 3. Exact squarefree count error bound |Q(x) - x sum mu(d)/d^2|^2 <= x for x = 1..100
    max_err_ratio = Fraction(0)
    for x in range(1, 101):
        M = math.isqrt(x)
        q_val = sum(mobius(d) * (x // (d * d)) for d in range(1, M + 1))
        main_term = Fraction(x) * sum(Fraction(mobius(d), d * d) for d in range(1, M + 1))
        err = abs(Fraction(q_val) - main_term)
        require(err * err <= x, f"squarefree count error violated at x={x}: err={err}")
        ratio = (err * err) / x
        if ratio > max_err_ratio:
            max_err_ratio = ratio

    # 4. Exact k = 2 Dirichlet convolution Cauchy-Schwarz energy bound on S = {2, 3, 5, 6}
    S = [2, 3, 5, 6]
    c = {n: Fraction(mobius(n), n) for n in S}
    conv = defaultdict(Fraction)
    fibers = defaultdict(int)
    for a in S:
        for b in S:
            conv[a * b] += c[a] * c[b]
            fibers[a * b] += 1
    lhs_mom = sum(v * v for v in conv.values())
    d_max = max(fibers.values())
    sum_c2 = sum(v * v for v in c.values())
    rhs_mom = Fraction(d_max) * (sum_c2 * sum_c2)
    require(lhs_mom <= rhs_mom, f"higher moment bound failed: {lhs_mom} > {rhs_mom}")
    require(d_max == 2, f"unexpected max fiber size on {S}: {d_max}")

    # 5. Exact Markov concentration exponent (eps = 1/10, A = 2)
    eps = Fraction(1, 10)
    A = Fraction(2)
    k = math.ceil(A / eps)
    delta = Fraction(k) * eps
    net_exp = Fraction(k) - 2 * Fraction(k) * eps - Fraction(k) + delta
    require(k == 20 and delta == 2 and net_exp <= -A, f"Markov exponent failed: k={k}, net={net_exp}")

    # 6. Exceptional-phase sign removal check for n = 1..30 at tau = 0 (z_p* = -1)
    for n in range(1, 31):
        mu = mobius(n)
        pf = prime_factors_distinct(n)
        chi_star = (-1) ** len(pf)
        require(mu * chi_star == mu * mu, f"exceptional phase check failed at n={n}")

    cert = {
        "revision": "v11-b10",
        "title": "Quantitative Prime-Torus Tensor Geometry & Moment Concentration",
        "quadratic_energy_P235": str(energy),
        "squarefree_identities_checked": 60,
        "squarefree_error_max_x": 100,
        "conv_k2_S2356_lhs": str(lhs_mom),
        "conv_k2_S2356_dmax": d_max,
        "conv_k2_S2356_rhs": str(rhs_mom),
        "markov_eps_1_10_A_2_k": k,
        "markov_net_exp": str(net_exp),
        "exceptional_phase_checked": 30,
    }
    payload = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()

    if args.expected_sha256 is not None and digest != args.expected_sha256:
        print(f"CERT_SHA_MISMATCH: got={digest} expected={args.expected_sha256}", file=sys.stderr)
        sys.exit(1)

    pathlib.Path(args.out).write_bytes(payload)
    print(f"CERT_B10_OK sha256={digest}")


if __name__ == "__main__":
    main()

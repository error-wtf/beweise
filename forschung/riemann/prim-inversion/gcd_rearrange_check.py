"""Exact finite controls: gcd bijection and support of mu * mu, with no fitted inputs."""
from collections import Counter
from fractions import Fraction
from math import gcd


def mu(n):
    """Trial division, independent of the sieve used for the box experiment."""
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


def product_coefficient(n, cutoff):
    """Prime-by-prime: a repeated prime must go once into each factor."""
    remaining, common, sign = n, 1, 1
    singletons = []
    p = 2
    while p <= remaining:
        exponent = 0
        while remaining % p == 0:
            exponent += 1
            remaining //= p
        if exponent > 2:
            return 0
        if exponent == 2:
            common *= p
        if exponent == 1:
            sign = -sign
            singletons += [p]
        p += 1
    allocations = [(common, common)]
    for p in singletons:
        allocations = [(p * a, b) for a, b in allocations] + [(a, p * b) for a, b in allocations]
    return sign * sum(a <= cutoff and b <= cutoff for a, b in allocations)


def run(n):
    mobius = {a: mu(a) for a in range(1, n + 1)}
    sf = {a for a, weight in mobius.items() if weight}
    pairs = {(a, b) for a in sf for b in sf}
    triples = {(d, r, s) for d in sf for r in sf if d*r <= n and gcd(d, r) == 1
               for s in sf if d*s <= n and gcd(d, s) == gcd(r, s) == 1}
    images = {(d := gcd(a, b), a // d, b // d) for a, b in pairs}
    if images != triples or {(d*r, d*s) for d, r, s in triples} != pairs or len(pairs) != len(triples):
        raise AssertionError('gcd bijection')
    original, rearranged = Counter(), Counter()
    for a, u in mobius.items():
        for b, v in mobius.items():
            original[a*b] += u*v
    for d, r, s in triples:
        rearranged[d*d*r*s] += mobius[d]**2 * mobius[r] * mobius[s]
    if original != rearranged:
        raise AssertionError('gcd coefficient equality')
    for k in range(1, n*n + 1):
        if original[k] != product_coefficient(k, n):
            raise AssertionError(('prime allocation coefficient', n, k))
    weights = {k: (k * 7919) % 101 - 49 for k in original}
    left = sum(original[k] * w for k, w in weights.items())
    right = sum(rearranged[k] * w for k, w in weights.items())
    weighted_left = sum(Fraction(original[k] * w, k) for k, w in weights.items())
    weighted_right = sum(Fraction(rearranged[k] * w, k) for k, w in weights.items())
    if left != right or weighted_left != weighted_right:
        raise AssertionError('weighted equality')
    print(f'N={n}: pairs=triples={len(triples)}, coefficients={n*n}, sum={left}, rational equality PASS')


if __name__ == '__main__':
    # False squarefree-n and unrestricted-divisor formulas are both detectable.
    for k, cutoff, expected in [(4, 2, 1), (8, 8, 0), (12, 6, -2), (36, 6, 1), (6, 3, 2)]:
        if product_coefficient(k, cutoff) != expected:
            raise AssertionError((k, cutoff, expected))
    print('Prime power and box controls (4, 8, 12, 36, 6) PASS')
    for limit in (0, 1, 50, 200):
        run(limit)
    print('GCD_REARRANGE PASS')

"""Exact controls for GcdSplit.lean (no proof claim, no fitting): Moebius identity for squarefree
pairs, index-set bijection pair <-> triple, and the weighted bilinear-to-Q_d identity with
rational arithmetic. Standard library only."""
from fractions import Fraction
import math

N = 400

def mobius_sieve(n):
    mu = [1] * (n + 1); mu[0] = 0
    primes = []; is_c = bytearray(n + 1)
    for i in range(2, n + 1):
        if not is_c[i]:
            primes.append(i); mu[i] = -1
        for p in primes:
            v = i * p
            if v > n: break
            is_c[v] = 1
            if i % p == 0:
                mu[v] = 0; break
            mu[v] = -mu[i]
    return mu

def squarefree(n, mu):
    return mu[n] != 0

def main():
    mu = mobius_sieve(4 * N + 1)
    # 1. mu(a)mu(b) = mu(d)^2 mu(r) mu(s) for all squarefree a,b <= N (exact integers)
    bad = [ (a, b) for a in range(1, N + 1) for b in range(1, N + 1)
            if squarefree(a, mu) and squarefree(b, mu)
            and mu[a] * mu[b] != mu[math.gcd(a, b)] ** 2 * mu[a // math.gcd(a, b)] * mu[b // math.gcd(a, b)] ]
    print('GCD_SPLIT_IDENTITY', 'PASS' if not bad else 'FAIL', f'squarefree pairs a,b<={N}', 'mismatches', len(bad))
    # 2. index-set bijection: #squarefree pairs in the box == #non-vanishing triples
    #    (d,r,s squarefree, (r,s)=1, (rs,d)=1, dr<=A, ds<=B)
    for A, B in ((30, 30), (48, 20), (60, 60)):
        pairs = sum(1 for a in range(1, A + 1) for b in range(1, B + 1) if squarefree(a, mu) and squarefree(b, mu))
        triples = 0
        for d in range(1, A + 1):
            for r in range(1, A // d + 1):
                if math.gcd(d, r) != 1 or not (squarefree(d, mu) and squarefree(r, mu)): continue
                for s in range(1, B // d + 1):
                    if math.gcd(r, s) == 1 and math.gcd(d, s) == 1 and squarefree(s, mu): triples += 1
        print('INDEX_BIJECTION', f'A={A} B={B}', 'pairs', pairs, 'triples', triples, 'PASS' if pairs == triples else 'FAIL')
    # 3. weighted identity with h(n) = 1/n^2 and h(n) = (-1)^Omega(n)/n, exact rationals
    def omega(n):
        c = 0; m = n; p = 2
        while p * p <= m:
            while m % p == 0: m //= p; c += 1
            p += 1
        return c + (1 if m > 1 else 0)
    for name, h in (('1/n^2', lambda n: Fraction(1, n * n)), ('(-1)^Omega/n', lambda n: Fraction((-1) ** omega(n), n))):
        A = B = 48
        lhs = sum((Fraction(mu[a] * mu[b], a * b) * h(a * b) for a in range(1, A + 1) for b in range(1, B + 1)), Fraction(0))
        rhs = Fraction(0)
        for d in range(1, A + 1):
            for r in range(1, A // d + 1):
                if math.gcd(d, r) != 1: continue
                for s in range(1, B // d + 1):
                    if math.gcd(r, s) == 1 and math.gcd(d, s) == 1:
                        rhs += Fraction(mu[d] ** 2 * mu[r] * mu[s], d * d * r * s) * h(d * d * r * s)
        print('WEIGHTED_IDENTITY', name, f'A=B={A}', f'lhs={lhs}', f'rhs={rhs}', 'PASS' if lhs == rhs else 'FAIL')

if __name__ == '__main__':
    main()

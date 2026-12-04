"""Exact control for MuMuCoefficients.lean (RH line): coefficients of mu * mu.

    (mu*mu)(n) = sum_{a | n} mu(a) mu(n/a)      (trial division, independent of any sieve)
    nonzero  <=>  n = d^2 m with d, m squarefree and coprime (n cube-free in the prime-exponent sense),
    value    =   mu(m) * tau(m)   (tau = number of divisors = 2^omega(m) on squarefree m),
    and (mu*mu)(n) = 0 whenever p^3 | n for a prime p.
Checks all n <= LIMIT exactly; also a negative control (n = 4 must be +1, n = 8 must be 0)."""
LIMIT = 5000
import math


def mu(n):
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


def divisors(n):
    return [r for r in range(1, n + 1) if n % r == 0]


def decomposition(n):
    """n = d^2 m with d, m squarefree, coprime, if it exists (else None)."""
    d = 1
    m = n
    p = 2
    while p * p <= m:
        if m % (p * p) == 0:
            d *= p
            m //= p * p
        p += 1
    # a prime left in m after extracting p^2 means exponent >= 3: not a valid d^2·m decomposition
    return (d, m) if mu(d) != 0 and mu(m) != 0 and math.gcd(d, m) == 1 else None


def run():
    mumu = {n: sum(mu(a) * mu(n // a) for a in divisors(n)) for n in range(1, LIMIT + 1)}
    for n in range(1, LIMIT + 1):
        dec = decomposition(n)
        if dec is None:
            assert mumu[n] == 0, ('should vanish', n, mumu[n])
        else:
            d, m = dec
            assert mu(d) != 0 and mu(m) != 0 and d * d * m == n
            assert mumu[n] == mu(m) * len(divisors(m)), ('coefficient', n, mumu[n], d, m)
    primes = [p for p in range(2, 100) if mu(p) == -1]
    for p in primes:
        for k in range(1, LIMIT // p ** 3 + 1):
            assert mumu[p ** 3 * k] == 0, ('cube', p, k)
    assert mumu[4] == 1 and mumu[8] == 0 and mumu[36] == 1 and mumu[12] == -2 and mumu[72] == 0
    print(f'n<= {LIMIT}: support/value/cube checks PASS; n=4 -> {mumu[4]}, n=8 -> {mumu[8]}, '
          f'n=12 -> {mumu[12]}, n=36 -> {mumu[36]}, n=72 -> {mumu[72]}')


if __name__ == '__main__':
    run()
    print('MUMU_COEFFICIENTS PASS')

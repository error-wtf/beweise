"""RH-consistency test of the unbalanced part of the signed producer.
S(X) = sum_{b in [X,2X]} mu(b)/b * K(b/X), K(u) = exp(-((u-1.5)/0.18)^2) (smooth bump on [1,2]).
Mellin (RH_GRENZEN.md §1): int S(X) X^{-s-1} dX = Khat(s)/zeta(1+s) with Khat(s) = int_1^2 K(u) u^{s-1} du;
inversion S(X) = (1/2 pi i) int Khat(s) X^s / zeta(1+s) ds (line shifted across the zeros).
Under RH every pole has Re s = 1/2, so sqrt(X) S(X) is a bounded oscillating quantity; a zero with
Re rho = theta > 1/2 would force |S(X)| ~ X^{theta-1} along some subsequence. Numerics = counterexample
search only (no proof). Mertens values M(10^k) are cross-checked against the literature (validation of the sieve)."""
import math, sys
import numpy as np

def moebius_sieve(N):
    """Moebius via smallest-prime-factor sieve, numpy; O(N log log N) time, ~3 memory words per n."""
    spf = np.arange(N + 1, dtype=np.int32)
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            spf[i * i::i] = np.minimum(spf[i * i::i], i)
    n = np.arange(N + 1, dtype=np.int64)
    par = np.zeros(N + 1, np.uint8); sq = np.ones(N + 1, bool); mu = np.ones(N + 1, np.int8); mu[0] = 0
    while True:
        act = n > 1
        if not act.any(): break
        idx = np.nonzero(act)[0]
        p = spf[n[idx]]; m = n[idx] // p   # smallest prime factor of the CURRENT value
        sq[idx] &= (m % p != 0)
        par[idx] ^= 1
        n[idx] = m
    mu[sq] = np.where(par[sq] == 0, 1, -1).astype(np.int8); mu[0] = 0
    mu[~sq] = 0
    return mu

def K(u):
    return np.exp(-((u - 1.5) / 0.18) ** 2)

if __name__ == '__main__':
    Xmax = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 8
    mu = moebius_sieve(2 * Xmax)
    M = np.cumsum(mu.astype(np.int64))
    for k in range(4, int(round(math.log10(Xmax))) + 1):
        print(f'M(10^{k}) = {M[10 ** k]}   M(x)/sqrt(x) = {M[10 ** k] / math.sqrt(10 ** k):+.4f}')
    print('== S(X) = sum_b mu(b)/b K(b/X), b in [X,2X]: sqrt(X)*S(X) bounded under RH')
    for k in range(4, int(round(math.log10(Xmax))) + 1):
        X = 10 ** k
        b = np.arange(X, 2 * X + 1)
        S = float(np.sum(mu[X:2 * X + 1] / b * K(b / X)))
        print(f'X=10^{k}: sqrt(X)*S(X) = {math.sqrt(X) * S:+.4f}   (trivial bound sqrt(X)*log2 = {math.sqrt(X) * math.log(2):.1f})')

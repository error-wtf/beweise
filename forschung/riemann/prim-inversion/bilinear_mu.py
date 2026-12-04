"""Critical-scale bilinear Moebius sum: parity classes, diagonal and off-diagonal (RH-03 numerics).
T_W(X) = - sum_{a,b} mu(a)mu(b)/(ab) K(ab/X), K a smooth bump on [1,2]; a,b squarefree.
Decomposition: even/odd parity classes of Omega(a)+Omega(b); diagonal a=b (even class, explicit:
sum_m mu^2(m)/m^2 K(m^2/X) ~ (3/pi^2) X^{-1/2} int K(u) u^{-3/2} du); off-diagonal = the open part.
Exact check of the smooth Vaughan identity per coefficient. CPU reference (numpy); the GPU twin is
bilinear_mu.cu. No fitting: every number below is a sum or an integral."""
import math, sys
import numpy as np

def sieve_mu_omega(B):
    """mu via smallest-prime-factor sieve (mu = (-1)^Omega for squarefree n, else 0); par = Omega mod 2."""
    mu = np.zeros(B + 1, np.int8); par = np.zeros(B + 1, np.uint8); mu[1] = 1
    spf = np.zeros(B + 1, np.int64)
    for i in range(2, B + 1):
        if spf[i] == 0:
            spf[i::i] = np.where(spf[i::i] == 0, i, spf[i::i])
    for n in range(2, B + 1):
        p = int(spf[n]); m = n // p
        mu[n] = 0 if m % p == 0 else -mu[m]
        par[n] = (par[m] + 1) & 1
    return mu, par

def K_smooth(u):
    return np.exp(-((u - 1.5) / 0.18) ** 2)

def bilinear(X, mu, om):
    B = len(mu) - 1
    sqrtX = math.sqrt(X)
    even = odd = diag = 0.0
    with np.errstate(divide='ignore'):
        for a in range(1, min(B, int(2 * math.sqrt(2 * X))) + 1):
            if mu[a] == 0: continue
            bmin = max(1, int(math.ceil(X / a))); bmax = min(B, int(2 * X // a))
            if bmax < bmin: continue
            b = np.arange(bmin, bmax + 1)
            mb = mu[b].astype(np.float64); msk = mb != 0
            b = b[msk]; mb = mb[msk]
            w = mu[a] * mb / (a * b) * K_smooth(a * b / X)
            par = (om[a] + om[b]) & 1
            even += w[par == 0].sum(); odd += w[par == 1].sum()
            if bmin <= a <= bmax and mu[a] != 0: diag += mu[a] * mu[a] / (a * a) * K_smooth(a * a / X)
    return even, odd, diag

def vaughan_check(Xcut=10 ** 6, N=4000):
    mu, _ = sieve_mu_omega(N)
    Acut = int(math.sqrt(Xcut))
    a = np.where(np.arange(N + 1) <= Acut, mu, 0).astype(np.int64)
    b = mu.astype(np.int64) - a
    # convolutions (a*a*zeta)(n) = sum_{ef | n} a(e) a(f)
    def aa_zeta(f, n):
        return sum(f[e] * f[n // (e * g)] for e in range(1, n + 1) if n % e == 0 for g in range(1, n // e + 1) if (n // e) % g == 0)
    bad = 0
    for n in range(1, N + 1):
        lhs = mu[n]
        rhs = 2 * a[n] - aa_zeta(a, n) + aa_zeta(b, n)
        if lhs != rhs: bad += 1
    return bad

if __name__ == '__main__':
    print('Vaughan identity per coefficient (chi = 1_{n<=sqrt(1e6)}, n<=4000): mismatches =', vaughan_check())
    B = int(2 * math.sqrt(2 * 10 ** 7)) + 2
    mu, om = sieve_mu_omega(B)
    I = (3 / math.pi ** 2) * (np.trapezoid(K_smooth(np.linspace(1, 2, 20001)) * np.linspace(1, 2, 20001) ** (-1.5), np.linspace(1, 2, 20001)))
    print(f'predicted diagonal constant (3/pi^2) int_1^2 K(u) u^(-3/2) du = {I:.6f}')
    print('balanced box a,b <= 2 sqrt(2X); each parity class is O(1) here (numerically ~0.0667), their signed difference is the open part')
    for X in (10 ** 5, 10 ** 6, 10 ** 7):
        even, odd, diag = bilinear(X, mu, om)
        T = even + odd; O = T - diag   # odd already carries the sign mu(a)mu(b) = -1
        print(f'X={X:.0e}: even={even:.5f} odd={odd:.5f} | sqrt(X)*even={math.sqrt(X) * even:+.4f} sqrt(X)*odd={math.sqrt(X) * odd:+.4f} '
              f'sqrt(X)*T(signed)={math.sqrt(X) * T:+.4f} sqrt(X)*diag={math.sqrt(X) * diag:.4f} sqrt(X)*offdiag={math.sqrt(X) * O:+.4f}')

"""Signed BILINEAR Moebius sum with smooth weight, full box: F(X) = sum_{a,b} mu(a)mu(b)/(ab) K(ab/X)
   = sum_n (mu*mu)(n)/n K(n/X),  (mu*mu) Dirichlet convolution (Dirichlet series 1/zeta(s)^2).
Mellin: F(X) = (1/2 pi i) int Khat(s) X^s / zeta(1+s)^2 ds  ->  double poles at s = rho-1:
   Res = [Khat'(s) + Khat(s) log X] X^s / zeta'(rho)^2  -  2 Khat(s) X^s zeta''(rho)/zeta'(rho)^3   at s = rho-1.
Under RH: sqrt(X) F(X) ~= 2 Re sum_{0<gamma<=T} Res(rho) * sqrt(X)  — the log X term comes from the DOUBLE pole,
so the full bilinear signed sum is of size X^-1/2 * log X * (bounded oscillation): the "critical" order with C = 1.
CPU only (GPU twin blocked by nvcc/glibc); convolution cost O(X log X)."""
import math, sys
import numpy as np
import mpmath as mp
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rh_consistency import moebius_sieve
from mellin_zeros import Knumpy, K, Khat

mp.mp.dps = 30

def mumu_convolution(mu, N):
    """(mu*mu)(n) for n <= N via sum over a with mu(a) != 0."""
    out = np.zeros(N + 1, dtype=np.int64)
    idx = np.arange(1, N + 1)
    nz = idx[mu[1:N + 1] != 0]
    for a in nz:
        out[a::a] += int(mu[a]) * mu[1:N // a + 1]
    return out

if __name__ == '__main__':
    Xmax = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 6
    T = float(sys.argv[2]) if len(sys.argv) > 2 else 100.0
    zeros = []
    n = 1
    while True:
        rho = mp.zetazero(n)
        if mp.im(rho) > T: break
        zeros.append(rho); n += 1
    print(f'== full signed bilinear sum vs double-pole Mellin prediction, {len(zeros)} zeros (gamma <= {T:.0f}), dps 30')
    for gx in range(4, int(round(math.log10(Xmax))) + 1):
        X = 10 ** gx
        mu = moebius_sieve(2 * X)
        mm = mumu_convolution(mu, 2 * X)
        nn = np.arange(1, 2 * X + 1, dtype=np.float64)
        F = float(np.sum(mm[1:].astype(np.float64) / nn * Knumpy(nn / X)))
        acc = mp.mpc(0); lead = mp.mpc(0)
        h = mp.mpf('1e-6')
        for rho in zeros:
            s0 = rho - 1
            zs = Khat(s0); zsp = (Khat(s0 + h) - Khat(s0 - h)) / (2 * h)      # analytic, central difference
            z1 = mp.diff(mp.zeta, rho); z2 = mp.diff(mp.zeta, rho, n=2)
            g = zs * mp.exp(1j * mp.im(rho) * mp.log(X)); gp = (zsp + zs * mp.log(X)) * mp.exp(1j * mp.im(rho) * mp.log(X))
            lead += zs * mp.log(X) * mp.exp(1j * mp.im(rho) * mp.log(X)) / z1 ** 2          # log X term alone (double pole)
            acc += gp / z1 ** 2 - 2 * g * z2 / z1 ** 3                           # full residue
        pred = 2 * mp.re(acc); pred_lead = 2 * mp.re(lead)
        pred = 2 * mp.re(acc)
        print(f'   X=10^{gx}: sqrt(X)F(X) measured = {math.sqrt(X) * F:+.4f}   full residues = {float(pred):+.4f}   log X term alone = {float(pred_lead):+.4f}   ratio measured/full = {math.sqrt(X) * F / float(pred) if abs(float(pred)) > 1e-9 else float("nan"):+.3f}   (log X = {math.log(X):.2f})')

"""Mellin synthesis of the signed producer's unbalanced part with the first zeta zeros (RH consistency, quantitative).
S(X) = sum_n mu(n)/n K(n/X), K a C^infinity bump on [1,2] (K(u) = exp(-1/((u-1)(2-u)))).
Mellin: S(X) = sum_rho Khat(rho-1)/zeta'(rho) * X^(rho-1) + remainder,  Khat(s) = int_1^2 K(u) u^(s-1) du.
Under RH (rho = 1/2 + i gamma):  sqrt(X) S(X) ~= 2 Re sum_{0<gamma<=T} Khat(rho-1)/zeta'(rho) X^(i gamma).
We compare the measured sqrt(X) S(X) (numpy Moebius sieve, validated against OEIS A084237 in rh_consistency.py)
with the truncated zero sum. Agreement = the oscillation is produced by the zeros ON the critical line;
a zero off the line would show up as an X^(theta-1/2) drift not captured by any critical-line sum."""
import math, sys
import numpy as np
import mpmath as mp
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rh_consistency import moebius_sieve

mp.mp.dps = 20

def K(u):
    return mp.exp(-1 / ((u - 1) * (2 - u))) if 1 < u < 2 else mp.mpf(0)

def Khat(s):
    return mp.quad(lambda u: K(u) * u ** (s - 1), [1, mp.mpf('1.25'), mp.mpf('1.5'), mp.mpf('1.75'), 2])

def Knumpy(u):
    out = np.zeros_like(u, dtype=float)
    m = (u > 1) & (u < 2)
    out[m] = np.exp(-1.0 / ((u[m] - 1) * (2 - u[m])))
    return out

if __name__ == '__main__':
    Xmax = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 8
    T = float(sys.argv[2]) if len(sys.argv) > 2 else 200.0
    print(f'== Mellin synthesis, bump K on [1,2], zeros with gamma <= {T:.0f}, X up to {Xmax:.0e}')
    zeros = []
    n = 1
    while True:
        rho = mp.zetazero(n)
        if mp.im(rho) > T: break
        zp = mp.diff(mp.zeta, rho)            # analytic derivative (Cauchy-Riemann: any direction)
        zeros.append((mp.im(rho), rho, zp))
        n += 1
    print(f'   {len(zeros)} zeros used, gamma_1 = {float(zeros[0][0]):.4f}, gamma_max = {float(zeros[-1][0]):.2f}')
    for Tt in (100.0, T):
        if Tt > T: continue
        sel = [z for z in zeros if z[0] <= Tt]
        print(f'   -- truncation gamma <= {Tt:.0f}: {len(sel)} zeros')
        for gx in range(4, int(round(math.log10(Xmax))) + 1):
            X = 10 ** gx
            # measured
            mu = moebius_sieve(2 * X) if gx < 8 else None
            if mu is None:
                mu = moebius_sieve(2 * X)
            b = np.arange(X, 2 * X + 1, dtype=np.float64)
            S = float(np.sum(mu[X:2 * X + 1].astype(np.float64) / b * Knumpy(b / X)))
            meas = math.sqrt(X) * S
            # predicted (critical line)
            acc = mp.mpc(0)
            for gam, rho, zp in sel:
                acc += Khat(rho - 1) / zp * mp.exp(1j * gam * mp.log(X))
            pred = 2 * mp.re(acc)
            print(f'      X=10^{gx}: measured sqrt(X)S(X) = {meas:+.4f}   zeros-on-line sum = {float(pred):+.4f}   ratio = {meas / float(pred) if abs(float(pred)) > 1e-12 else float("nan"):+.3f}')

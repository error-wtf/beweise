"""Box vs full signed bilinear Moebius sum with ONE kernel (the bell K(u) = exp(-((u-1.5)/0.18)^2) on [1,2]).

Sums (sign convention of bilinear_mu.py / mellin_bilinear.py: T = + sum mu(a)mu(b)/(ab) K(ab/X)):
  full    F(X)     = sum_n (mu*mu)(n)/n K(n/X)                       (all factorisations n = ab)
  box     T_box(X) = sum_{a,b <= H=2 sqrt(2X), ab in [X,2X]} ...      (balanced box)
  rect    T_rect(X) = sum_{a <= 2 sqrt(2X), b <= B0=2 sqrt(2e7)} ...   (what bilinear_mu.py's default run
                                                                     actually sums for X <= 1e7: sieve bound B0)
Questions: (i) reproduce the documented +0.12/+0.41/+0.28 for X=1e5..1e7 and compare with the TRUE box;
(ii) with the same kernel, RMS over a log-uniform X-grid of sqrt(X)F versus sqrt(X)T_box.
Predictions (no fitting; each is a sum or an integral):
  random-sign model, box:  RMS(sqrt(X) T_box) = (6/pi^2) sqrt(log 8 * I2),  I2 = int_1^2 K(u)^2 u^{-2} du
                            (each pair (a,b) is one term; number of factorisations per n in the box is ~ log 8)
  Mellin, full:            log X term of sqrt(X)F = 2 Re sum_gamma c_gamma X^{i gamma}, c = Khat(rho-1)/zeta'(rho),
                            RMS over X = sqrt(2 sum |c_gamma|^2) * log X   (double pole; C = 1)
Standard library + numpy + mpmath. CPU (GPU twin blocked, see README)."""
import math, sys, time
import numpy as np
import mpmath as mp
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bilinear_mu import sieve_mu_omega, K_smooth

def mumu_convolution(mu, N):
    out = np.zeros(N + 1, dtype=np.int64)
    idx = np.arange(1, N + 1)
    nz = idx[mu[1:N + 1] != 0]
    for a in nz:
        out[a::a] += int(mu[a]) * mu[1:N // a + 1]
    return out

def pair_sum(X, mu, alim, blim):
    """sum_{a<=alim, b<=blim, ab in [X,2X]} mu(a)mu(b)/(ab) K(ab/X)  (K vanishes outside [1,2])."""
    tot = 0.0
    for a in range(1, min(alim, len(mu) - 1, int(2 * X)) + 1):
        if mu[a] == 0: continue
        bmin = max(1, int(math.ceil(X / a))); bmax = min(blim, len(mu) - 1, int(2 * X // a))
        if bmax < bmin: continue
        b = np.arange(bmin, bmax + 1)
        mb = mu[b]; msk = mb != 0
        b = b[msk]; mb = mb[msk].astype(np.float64)
        tot += float(np.sum(mu[a] * mb / (a * b) * K_smooth(a * b / X)))
    return tot

if __name__ == '__main__':
    t0 = time.time()
    B0 = int(2 * math.sqrt(2 * 10 ** 7)) + 2
    Xmax = 2 * 10 ** 7
    N = 2 * Xmax
    mu, _ = sieve_mu_omega(N)
    print(f'sieve to {N:.0e} in {time.time() - t0:.0f} s; M(10^4)={int(mu[1:10**4+1].sum())} M(10^5)={int(mu[1:10**5+1].sum())} M(10^6)={int(mu[1:10**6+1].sum())} M(10^7)={int(mu[1:10**7+1].sum())} (OEIS A084237: -23, -48, 212, 1037)', flush=True)
    t1 = time.time()
    mm = mumu_convolution(mu, N)
    print(f'(mu*mu) convolution to {N:.0e} in {time.time() - t1:.0f} s', flush=True)
    del mu; mu, _ = sieve_mu_omega(int(2 * math.sqrt(2 * Xmax)) + 2)   # small sieve for the pair sums
    # (i) reproduction of the documented region vs the true box
    print('== (i) documented region (b <= B0=2sqrt(2e7)) vs TRUE balanced box; same bell kernel; sqrt(X)*T')
    for X in (10 ** 5, 10 ** 6, 10 ** 7):
        H = int(2 * math.sqrt(2 * X))
        r = pair_sum(X, mu, H, B0); bx = pair_sum(X, mu, H, H)
        n = np.arange(X, 2 * X + 1); F = float(np.sum(mm[n].astype(np.float64) / n * K_smooth(n / X)))
        print(f'   X={X:.0e}: rect(a<={H},b<={B0}) {math.sqrt(X) * r:+.4f}   box(a,b<={H}) {math.sqrt(X) * bx:+.4f}   full {math.sqrt(X) * F:+.4f}   (b-range in rect up to {min(B0, 2 * X // max(1, int(X / B0)))}, box up to {H})', flush=True)
    # (ii) RMS over a log-uniform grid
    print('== (ii) log-uniform grid X in [1e6, 2e7], 400 points; sqrt(X)*T per X', flush=True)
    J = 400
    grid = [10 ** 6 * 20 ** (j / (J - 1)) for j in range(J)]
    vb, vf, vr = [], [], []
    for j, X in enumerate(grid):
        H = int(2 * math.sqrt(2 * X))
        vb.append(math.sqrt(X) * pair_sum(X, mu, H, H))
        n = np.arange(int(X), int(2 * X) + 1); vf.append(math.sqrt(X) * float(np.sum(mm[n].astype(np.float64) / n * K_smooth(n / int(X)))))
        vr.append(math.sqrt(X) * pair_sum(X, mu, H, B0))
        if j % 100 == 99: print(f'   {j + 1}/{J} done ({time.time() - t0:.0f} s)', flush=True)
    vb, vf, vr = np.array(vb), np.array(vf), np.array(vr)
    half = J // 2
    def rms(v): return float(np.sqrt(np.mean(v ** 2)))
    print(f'   RMS sqrt(X)*T_box  = {rms(vb):.4f}   lower half {rms(vb[:half]):.4f}  upper half {rms(vb[half:]):.4f}  var ratio upper/lower {rms(vb[half:]) ** 2 / rms(vb[:half]) ** 2:.3f}')
    print(f'   RMS sqrt(X)*T_rect = {rms(vr):.4f}   lower half {rms(vr[:half]):.4f}  upper half {rms(vr[half:]):.4f}  var ratio upper/lower {rms(vr[half:]) ** 2 / rms(vr[:half]) ** 2:.3f}')
    print(f'   RMS sqrt(X)*F      = {rms(vf):.4f}   lower half {rms(vf[:half]):.4f}  upper half {rms(vf[half:]):.4f}  var ratio upper/lower {rms(vf[half:]) ** 2 / rms(vf[:half]) ** 2:.3f}')
    print(f'   RMS ratio full/box = {rms(vf) / rms(vb):.3f}   corr(F, box) = {float(np.corrcoef(vf, vb)[0, 1]):+.3f}   corr(F, rect) = {float(np.corrcoef(vf, vr)[0, 1]):+.3f}')
    I2 = float(np.trapezoid(K_smooth(np.linspace(1, 2, 200001)) ** 2 * np.linspace(1, 2, 200001) ** -2, np.linspace(1, 2, 200001)))
    pred_box = (6 / math.pi ** 2) * math.sqrt(math.log(8) * I2)
    print(f'   prediction box (random-sign model): (6/pi^2) sqrt(log 8 * I2) = {pred_box:.4f}   [I2 = {I2:.5f}]')
    mp.mp.dps = 20
    def Khat(gam):
        f = lambda u: mp.exp(-((u - mp.mpf('1.5')) / mp.mpf('0.18')) ** 2) * u ** (-mp.mpf('1.5') + 1j * gam)
        return mp.quad(f, [1, mp.mpf('1.5'), 2])
    s2 = mp.mpf(0); n = 1
    while True:
        rho = mp.zetazero(n)
        if mp.im(rho) > 100: break
        c = Khat(mp.im(rho)) / mp.diff(mp.zeta, rho); s2 += abs(c) ** 2; n += 1
    coef = float(mp.sqrt(2 * s2))
    print(f'   prediction full (Mellin, {n - 1} zeros gamma<=100): RMS of the log X term = sqrt(2 sum|c_gamma|^2) log X = {coef:.4f} * log X  -> at X=4.5e6: {coef * math.log(4.5e6):.3f}, at X=2e7: {coef * math.log(2e7):.3f}')
    import os
    if os.environ.get('BOX_VS_FULL_OUT'):
        np.save(os.environ['BOX_VS_FULL_OUT'], np.vstack([grid, vb, vr, vf]))
    print(f'exit 0 ({time.time() - t0:.0f} s)')

"""Model A (KG + saturating algebraic Xi = kappa u/(1+kappa' u), u = |Psi|^2): variational bound state.
Energy at fixed charge (I = N/(2 omega)) on the Gaussian family f^2 = A exp(-r^2/L^2), A = I/(pi^3/2 L^3):
    E(L) = (omega^2 + m^2) I + T/L^2 - g kappa int f^4/(1 + kappa' f^2) d^3x,   T = (3/2) I.
Dilation virial identity for Model A (stationarity along the family, Pohozaev/Derrick type):
    2 T = 3 int [V(u) - u V'(u)] ,  V(u) = -g kappa u^2/(1+kappa' u)  ->  V(u) - u V'(u) = g kappa u^2/(1+kappa' u)^2 > 0.
(First version of this script used 2T = -3 int V' f^2 — wrong sign/structure, corrected after the check failed.)
Bounded below iff g kappa <= m^2 kappa' (KG_EMT.md 7). Here: golden-section minimisation over L, virial check at the
minimum, binding check E_min vs m N, and the parameter scan across the boundedness threshold (CPU)."""
import math
import numpy as np

m2 = 1.0; N = 1.0

def energy(L, I, g, kap, kapP):
    A = I / (math.pi ** 1.5 * L ** 3)
    r = np.linspace(0, 8 * L, 40001)
    f2 = A * np.exp(-r ** 2 / L ** 2)
    V = -g * kap * f2 ** 2 / (1 + kapP * f2)
    intV = 4 * math.pi * np.trapezoid(V * r ** 2, r)
    T = 1.5 * I / L ** 2
    return T, intV

def E_of_L(L, om2, I, g, kap, kapP):
    T, intV = energy(L, I, g, kap, kapP)
    return (om2 + m2) * I + T + intV

def golden(fun, a, b, iters=200):
    gr = (math.sqrt(5) - 1) / 2
    c, d = b - gr * (b - a), a + gr * (b - a)
    for _ in range(iters):
        if fun(c) < fun(d): b, d = d, c; c = b - gr * (b - a)
        else: a, c = c, d; d = a + gr * (b - a)
    return (a + b) / 2

if __name__ == '__main__':
    print('== Model A variational bound state (Gaussian family, m = 1, omega = 0.8; scan over charge N and coupling g)')
    om = 0.8; kap, kapP = 1.0, 1.0
    for N in (1.0, 100.0, 1000.0, 10000.0):
        I = N / (2 * om)
        for g in (0.5, 0.9, 0.99, 0.999):        # g kappa/(m^2 kappa') = g -> bounded below iff g <= 1
            fun = lambda L: E_of_L(L, om ** 2, I, g, kap, kapP)
            Lmin = golden(fun, 0.3, 60.0)
            Emin = fun(Lmin)
            T, intV = energy(Lmin, I, g, kap, kapP)
            A = I / (math.pi ** 1.5 * Lmin ** 3)
            r = np.linspace(0, 8 * Lmin, 20001); f2 = A * np.exp(-r ** 2 / Lmin ** 2)
            Vp = -g * kap * (2 * f2 + kapP * f2 ** 2) / (1 + kapP * f2) ** 2
            V = -g * kap * f2 ** 2 / (1 + kapP * f2)
            rhs = 3 * 4 * math.pi * np.trapezoid((V - Vp * f2) * r ** 2, r)      # 3 int [V(u) - u V'(u)]
            print(f'   N={N:7.0f} g={g:5.3f}: L_min={Lmin:6.2f}  E_min/N={Emin / N:+.5f}  m={m2:.3f}  bound={Emin < m2 * N}  '
                  f'T/N={T / N:.5f} intV/N={intV / N:+.5f}  virial 2T={2 * T:+.4f} vs 3 int [V-u*dV]={rhs:+.4f}  |diff|/2T={abs(2 * T - rhs) / (2 * T):.1e}')

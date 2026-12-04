"""Model A (Xi = kappa u/(1+kappa' u), u = |Psi|^2): the energy functional that BELONGS to the field equation.

Repo state so far: field equation  box Psi = (m^2 - g Xi(u)) Psi  (KG_EMT.md 7, kg_emt_check.py)  but energy
estimated with the directly inserted density  -g Xi(u) u  (KG_EMT.md 9, modelA_variational.py).
Those two do not belong together: the EL equation of  E_direct = int [.. + m^2 u - g Xi(u) u]  is
box Psi = (m^2 + V_direct'(u)) Psi  with  V_direct' = -g kappa u (2 + kappa' u)/(1 + kappa' u)^2  != -g Xi(u).

Consistent construction (auxiliary field):  V(u, Xi) = -g Xi u + U(Xi),  U'(Xi) = g u(Xi) = g Xi/(kappa - kappa' Xi),
    U(Xi)   = -(g/kappa') Xi - (g kappa/kappa'^2) log(1 - kappa' Xi/kappa),      U'' = g kappa/(kappa - kappa' Xi)^2 > 0,
    V_eff(u) = -(g kappa/kappa'^2) [kappa' u - log(1 + kappa' u)],               V_eff' = -g Xi(u)   <- the field equation.
This script: exact symbolic checks (sympy), then the SAME Gaussian variational family as modelA_variational.py for both
potentials (the direct-model numbers are the positive control: they must reproduce KG_EMT.md 9).
"""
import math
import sympy as sp
import numpy as np

u, Xi, g, kap, kapP, m = sp.symbols('u Xi g kappa kappap m', positive=True)


def Xi_of(u_):
    return kap * u_ / (1 + kapP * u_)


def checks():
    U = -(g / kapP) * Xi - (g * kap / kapP ** 2) * sp.log(1 - kapP * Xi / kap)
    assert sp.simplify(sp.diff(U, Xi) - g * Xi / (kap - kapP * Xi)) == 0, 'U prime'
    assert sp.simplify(sp.diff(U, Xi).subs(Xi, Xi_of(u)) - g * u) == 0, 'U prime at Xi(u) = g u'
    U2 = sp.simplify(sp.diff(U, Xi, 2))
    assert sp.simplify(U2 - g * kap / (kap - kapP * Xi) ** 2) == 0, 'U second'
    Veff = sp.simplify((-(g * Xi * u).subs(Xi, Xi_of(u)) + U.subs(Xi, Xi_of(u))))
    closed = -(g * kap / kapP ** 2) * (kapP * u - sp.log(1 + kapP * u))
    assert sp.simplify(sp.expand_log(Veff, force=True) - closed) == 0, 'V_eff closed form'
    assert sp.simplify(sp.diff(closed, u) + g * Xi_of(u)) == 0, "V_eff' = -g Xi  (field equation box Psi = (m^2 - g Xi) Psi)"
    Vdir = -g * Xi_of(u) * u
    mismatch = sp.simplify(sp.diff(Vdir, u) + g * Xi_of(u))
    assert mismatch != 0, 'direct potential must NOT reproduce the field equation'
    series = sp.series(closed, u, 0, 4).removeO()
    assert sp.simplify(series + g * kap * u ** 2 / 2 - g * kap * kapP * u ** 3 / 3) == 0, 'small-u expansion'
    assert sp.simplify(series + g * kap * u ** 2 / 2) != 0, 'cubic term differs from direct model (-g kappa u^2/(1+kappa u) ~ -g kappa u^2/2 + g kappa kappap u^3/2)'
    s = sp.symbols('s', positive=True)
    vir = sp.simplify(closed.subs(u, s / kapP) - (s / kapP) * sp.diff(closed, u).subs(u, s / kapP))
    assert sp.simplify(vir - (g * kap / kapP ** 2) * (sp.log(1 + s) - s / (1 + s))) == 0, 'V - u V prime closed form'
    assert sp.simplify(sp.diff(sp.log(1 + s) - s / (1 + s), s) - s / (1 + s) ** 2) == 0, 'virial density increasing in s (>= 0)'
    bound = sp.simplify(g * kap / kapP + sp.diff(closed, u))             # P(u) >= (m^2 - g kappa/kappa') u  <=>  V_eff' >= -g kappa/kappa'
    assert bound == g * kap / (kapP * (1 + kapP * u)), 'V_eff prime >= -g kappa/kappa prime, with defect g kappa/(kappa prime (1+kappa prime u)) > 0'
    print('U_prime_at_Xi(u)=g u, U_second>0, V_eff closed form, V_eff_prime=-g Xi, V_eff-u*V_eff_prime>0 closed form: exact PASS')
    print('direct potential: V_direct_prime + g Xi =', sp.simplify(mismatch), ' (nonzero -> not the field equation)')
    print('V_eff(u) = -g kappa u^2/2 + g kappa kappap u^3/3 + O(u^4);  direct = -g kappa u^2/2 + g kappa kappap u^3/2 + O(u^4)')
    return True


m2 = 1.0


def energy(L, I, g_, pot):
    A = I / (math.pi ** 1.5 * L ** 3)
    r = np.linspace(0, 8 * L, 40001)
    f2 = A * np.exp(-r ** 2 / L ** 2)
    if pot == 'eff':
        V = -g_ * (f2 - np.log1p(f2))
    else:
        V = -g_ * f2 ** 2 / (1 + f2)
    intV = 4 * math.pi * np.trapezoid(V * r ** 2, r)
    T = 1.5 * I / L ** 2
    return T, intV


def E_of_L(L, om2, I, g_, pot):
    T, intV = energy(L, I, g_, pot)
    return (om2 + m2) * I + T + intV


def golden(fun, a, b, iters=200):
    gr = (math.sqrt(5) - 1) / 2
    c, d = b - gr * (b - a), a + gr * (b - a)
    for _ in range(iters):
        if fun(c) < fun(d): b, d = d, c; c = b - gr * (b - a)
        else: a, c = c, d; d = a + gr * (b - a)
    return (a + b) / 2


if __name__ == '__main__':
    checks()
    print('== Model A Gaussian family (m = 1, omega = 0.8, kappa = kappa prime = 1): E(L) = (omega^2+m^2) I + 3I/(2L^2) + int V(f^2)')
    om = 0.8
    for pot, label in (('direct', 'direct  V = -g u^2/(1+u)   [control: KG_EMT.md 9]'),
                       ('eff', 'eff     V = -g (u - log(1+u)) [consistent with box Psi = (m^2 - g Xi) Psi]')):
        print('   --', label)
        for N in (1.0, 100.0, 1000.0, 10000.0):
            I = N / (2 * om)
            for g_ in (0.5, 0.9, 0.99, 0.999):
                fun = lambda L: E_of_L(L, om ** 2, I, g_, pot)
                Lmin = golden(fun, 0.3, 60.0)
                Emin = fun(Lmin)
                T, intV = energy(Lmin, I, g_, pot)
                A = I / (math.pi ** 1.5 * Lmin ** 3)
                r = np.linspace(0, 8 * Lmin, 20001); f2 = A * np.exp(-r ** 2 / Lmin ** 2)
                if pot == 'eff':
                    V = -g_ * (f2 - np.log1p(f2)); Vp = -g_ * f2 / (1 + f2)
                else:
                    V = -g_ * f2 ** 2 / (1 + f2); Vp = -g_ * (2 * f2 + f2 ** 2) / (1 + f2) ** 2
                rhs = 3 * 4 * math.pi * np.trapezoid((V - Vp * f2) * r ** 2, r)
                inner = fun(0.3) > Emin < fun(60.0)
                print(f'      N={N:7.0f} g={g_:5.3f}: L_min={Lmin:6.2f}  E_min/N={Emin / N:+.5f}  bound={Emin < N}  inner={inner}  '
                      f'intV/N={intV / N:+.5f}  virial 2T={2 * T:+.4f} vs 3 int[V-uV\']={rhs:+.4f}  |diff|/2T={abs(2 * T - rhs) / (2 * T):.1e}')

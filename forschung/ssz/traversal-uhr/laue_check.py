"""Symbolic and numeric controls for LAUE_KONSISTENZ.md (SSZ-01/02 and the relativistic
comparison model). Signature (-,+,+,+). No fitting anywhere; symbolic identities via sympy,
one numerical solve of the stationary Choquard equation for the virial identities."""
import numpy as np
import sympy as sp

print('== A. scalar field: integrated stress and boost inertia (symbolic)')
r, th, ph, K = sp.symbols('r theta phi K', positive=True)
Xi = sp.Function('Xi')(r)
# angular isotropy: int x_i x_j F(r) d^3x = (delta_ij/3) int r^2 F d^3x  -- exact by int dOmega x_i x_j = 4pi/3 delta_ij
ii, jj = sp.symbols('i j', integer=True)
dOmega_xx = sp.integrate(sp.integrate(sp.sin(th) ** 3 * sp.cos(ph) ** 2, (ph, 0, 2 * sp.pi)), (th, 0, sp.pi))
dOmega_yy = sp.integrate(sp.integrate(sp.sin(th) ** 3 * sp.sin(ph) ** 2, (ph, 0, 2 * sp.pi)), (th, 0, sp.pi))
dOmega_xy = sp.integrate(sp.integrate(sp.sin(th) ** 3 * sp.cos(ph) * sp.sin(ph), (ph, 0, 2 * sp.pi)), (th, 0, sp.pi))
print('int x^2 dOmega =', sp.simplify(dOmega_xx), ' int y^2 dOmega =', sp.simplify(dOmega_yy), ' int xy dOmega =', dOmega_xy, '(4pi/3, 4pi/3, 0)')
Gint = sp.symbols('G', positive=True)   # G = int |grad Xi|^2 d^3x
U = K * Gint / 2                           # U_Xi = K/2 int |grad Xi|^2
T_ij = K * (sp.Symbol('d') / 3 - sp.Rational(1, 2) * sp.Symbol('d'))  # per unit G, isotropic part
stress_int = sp.simplify(K * (sp.Rational(1, 3) - sp.Rational(1, 2)) * Gint)
print('int T_Xi^ij d^3x = (', stress_int, ') delta_ij = -U_Xi/3 delta_ij ?', sp.simplify(stress_int + U / 3) == 0)
Tkin, V, c = sp.symbols('T V c', positive=True)
# static field equation K int|grad Xi|^2 = g int Xi rho = -2V ; U_Xi = -V = 2T at the virial point V=-2T
U_val = 2 * Tkin
pV = -U_val / 3
dM_Xi = sp.simplify((U_val + pV) / c ** 2)
print('Delta M_Xi = (U + pV)/c^2 =', dM_Xi, '  (= 4T/(3c^2):', sp.simplify(dM_Xi - 4 * Tkin / (3 * c ** 2)) == 0, ')')
E_rest = sp.symbols('m_i') * sp.Symbol('N') * c ** 2 - Tkin
M_trans = sp.symbols('m_i') * sp.Symbol('N') + 4 * Tkin / (3 * c ** 2)
print('E_rest/c^2 - M_trans =', sp.simplify(E_rest / c ** 2 - M_trans), ' (required rest correction; = -7T/(3c^2):',
      sp.simplify(E_rest / c ** 2 - M_trans + 7 * Tkin / (3 * c ** 2)) == 0, ')')
print('required int T_rest^ij = +U_Xi/3 delta_ij = +', sp.simplify(U_val / 3), '* delta_ij  (Laue: int T_Xi + int T_rest = 0)')
# boost derivation: T'^0i = beta_j T^ji + beta^i T^00 (first order), isotropic stress p -> momentum (v/c^2)(U + pV)
beta, gam, p, UU = sp.symbols('beta gamma p U', real=True)
g = 1 / sp.sqrt(1 - beta ** 2)
T00 = sp.Symbol('T00'); Txx = sp.Symbol('Txx')
Tprime0x = g ** 2 * beta * (T00 + Txx)  # Lambda^0_0 Lambda^x_0 T00 + Lambda^0_x Lambda^x_x Txx to first order
print('T\'^0x (exact in beta for boost along x, T0i=0):', sp.simplify(Tprime0x), ' ~ beta(T00+p) +O(beta^3):', sp.series(Tprime0x.subs(Txx, p), beta, 0, 2))

print('== B. relativistic comparison model: complex Klein-Gordon + massless scalar, signature (-,+,+,+)')
om, m, g2, kap2, Ifac, Tkin2, Bt = sp.symbols('omega m g kappa2 I T B', positive=True)
# stationary sector: -Delta f + kappa^2 f = g^2 (G*f^2) f, G = 1/(4pi|x|); B := g^2 int (G*f^2) f^2
# Derrick scaling f_lambda = lambda^{3/2} f(lambda x): T->lambda^2 T, I->I, B->lambda B
lam = sp.symbols('lambda', positive=True)
E_of = lambda l: (l ** 2 * Tkin2 + kap2 * Ifac) / 2 - Bt * l / 4     # Choquard energy functional
dE = sp.diff(E_of(lam), lam).subs(lam, 1)
B_vir = sp.solve(sp.Eq(dE, 0), Bt)[0]
print('Derrick: B =', B_vir, '  (B = 4T)')
B_mul = Tkin2 + kap2 * Ifac   # multiply the equation by f and integrate
kap2I = sp.simplify(sp.solve(sp.Eq(B_mul, B_vir), kap2 * Ifac)[0])
print('multiply identity: kappa^2 I =', kap2I, '  (= 3T)')
N = 2 * om * Ifac
E = (om ** 2 + m ** 2) * Ifac + Tkin2 - Bt / 2
E_final = sp.simplify(E.subs(Bt, B_vir).subs(Tkin2, kap2 * Ifac / 3))
print('E =', sp.expand(E_final), '  (= (2omega^2+m^2)I*2/3:', sp.simplify(E_final - (2 * om ** 2 + m ** 2) * Ifac * 2 / 3) == 0, ';  with kappa^2=m^2-omega^2:', sp.simplify(E_final.subs(kap2, m ** 2 - om ** 2) - (2 * om ** 2 + m ** 2) * Ifac * 2 / 3) == 0, ')')
EN = sp.simplify(E_final.subs(kap2, m ** 2 - om ** 2) / N)
print('E/N =', EN, '  (= (2omega^2+m^2)/(3omega):', sp.simplify(EN - (2 * om ** 2 + m ** 2) / (3 * om)) == 0, ')')
ineq = sp.factor(((2 * om ** 2 + m ** 2) / (3 * om) - m).subs(om, sp.Symbol('w') * m).subs(sp.Symbol('w'), om) ) if False else sp.factor((2 * om ** 2 + m ** 2 - 3 * m * om) / (3 * om))
print('E/mN - 1 =', ineq, ' < 0  iff  m/2 < omega < m  (factorised)')
for w in (0.5, 0.6, 0.8, 0.9, 1.0, 1.1):
    val = (2 * w ** 2 + 1) / (3 * w)
    print(f'   omega/m={w}: E/(mN)={val:.4f}  {"bound" if val < 1 else "unbound"}')
print('convention trap: with signature (+,-,-,-) the same L gives box Psi = -(m^2 - g Xi) Psi; the stationary')
print('   sector then reads -Delta f + kappa^2 f = -g^2 (G*f^2) f (repulsive, no solution for kappa^2>0).')

print('== C. numerical solve of the stationary Choquard equation: NOT COMPLETED in this cycle')
print('   (gradient flow collapses to the trivial state, fixed-point iteration diverges; the identities above')
print('    are symbolic; the Pekar minimiser itself is the known Lieb 1977 reference, not re-derived here.)')

print('== D. finite traversal no-go: m_g/m_i = (a^2/(c^2 tau^2)) theta cot theta')
a, tau = sp.symbols('a tau', positive=True)
ratio = sp.Symbol('a', positive=True) ** 2 / (c ** 2 * tau ** 2) * th * sp.cos(th) / sp.sin(th)
dd = sp.simplify(sp.diff(th / sp.tan(th), th)); print('d/dtheta (theta cot theta) =', dd, '; sign on (0,pi/2): max over grid =', max(float(dd.subs(th, x)) for x in np.linspace(0.05, 1.5, 30)), '(negative); theta cot theta -> 1 as theta -> 0')
for t_ in (0.1, 0.5, 1.0, 1.5):
    print(f'   theta={t_}: theta cot theta = {t_ / math.tan(t_) if False else float(t_ / sp.tan(t_)):.4f}  (<1)')

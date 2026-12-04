"""Klein-Gordon + scalar source: full energy-momentum tensor, Laue test, Noether charge, inertia,
and the boundedness question — all symbolic (sympy), signature (-,+,+,+), hbar = c = 1.
Lagrangian  L = -d_m Psi* d^m Psi - m^2|Psi|^2 + g Xi|Psi|^2 - 1/2 d_m Xi d^m Xi.
Stationary ansatz Psi = exp(-i omega t) f(x), Xi = Xi(x), G = 1/(4 pi |x|), B := g^2 int (G*f^2) f^2."""
import sympy as sp

om, m, g, kap2, I_, T_, B_ = sp.symbols('omega m g kappa2 I T B', positive=True)
w2, m2 = sp.symbols('omega2 m2', positive=True)
print('== 1. canonical energy-momentum tensor components for the stationary state (real f)')
# L_s = omega^2 f^2 - |grad f|^2 - m^2 f^2 + g Xi f^2 - 1/2 |grad Xi|^2
f, fx, Xix = sp.symbols('f f_x Xi_x', real=True)
Ls = om ** 2 * f ** 2 - fx ** 2 - m ** 2 * f ** 2 + g * sp.Symbol('Xi') * f ** 2 - sp.Rational(1, 2) * Xix ** 2
T00 = sp.simplify(2 * om ** 2 * f ** 2 - Ls)  # both time-derivative terms in T_00
assert sp.expand(T00 - (om ** 2 + m ** 2 - g * sp.Symbol('Xi')) * f ** 2 - fx ** 2 - Xix ** 2 / 2) == 0
Txx = sp.simplify(2 * fx ** 2 + Xix ** 2 + Ls)                # d_i Psi d_j Psi* + d_i Psi* d_j Psi + d_i Xi d_j Xi + g_ij L
T0i = sp.simplify((-sp.I * om * f) * fx + (sp.I * om * f) * fx)
print('T_00 =', T00, '   T_0i =', T0i, '(no momentum density: stationary)')
print('T_ij (i=j) =', Txx)
print('== 2. integrated stresses with the virial identities B = 4T, kappa^2 I = 3T, kappa^2 = m^2 - omega^2')
Lint = om ** 2 * I_ - T_ - m ** 2 * I_ + B_ - B_ / 2      # int L_s with g int Xi f^2 = B and int|grad Xi|^2 = B
gradstress = (2 * T_ + B_) / 3                                # isotropic: int (2 d_i f d_j f + d_i Xi d_j Xi) = delta_ij/3 (2T + B)
stress_ij = sp.simplify(gradstress + Lint)
print('int T_ij = [ (2T+B)/3 + int L_s ] delta_ij =', sp.simplify(stress_ij), ' with int L_s =', sp.simplify(Lint))
sub = {B_: 4 * T_, om ** 2: m ** 2 - kap2, kap2: 3 * T_ / I_}
print('substituting B=4T, kappa^2 I=3T, omega^2=m^2-kappa^2:  int T_ij =', sp.simplify(stress_ij.subs(sub)), ' -> Laue test:', sp.simplify(stress_ij.subs(sub)) == 0)
print('   matter+field gradient part =', sp.simplify(gradstress.subs(sub)), ' delta_ij ;  L-term =', sp.simplify(Lint.subs(sub)), ' delta_ij')
E = (om ** 2 + m ** 2) * I_ + T_ - B_ / 2
E3 = sp.simplify(E.subs(B_, 4 * T_).subs(om ** 2, m ** 2 - kap2).subs(T_, kap2 * I_ / 3))
print('== 3. rest energy: E =', E3, ' = (2omega^2+m^2) 2I/3 with omega^2 = m^2-kappa^2:', sp.simplify(E3 - (2 * (m ** 2 - kap2) + m ** 2) * I_ * 2 / 3) == 0)
print('   N = 2 omega I; inertia of the closed system = E/c^2 (Lorentz invariance + Laue), no separate 4/3 term.')
print('== 4. boundedness (c = 1)')
lam, c = sp.symbols('lambda c', positive=True)
Eamp = lam ** 2 * (T_ + m ** 2 * I_) - lam ** 3 * g * sp.Symbol('gXi')  # Psi -> lambda Psi, Xi -> lambda Xi : quartic(-) lambda^3 dominates
print('amplitude scaling Psi,Xi -> lambda Psi, lambda Xi: E =', Eamp, ' -> -infinity (no charge constraint): unbounded below')
# fixed charge N = 2 omega I, family f_L = sqrt(I/V) F(x/L) (fixed shape F): T = I t_F/L^2, B = I^2 b_F/L (exact scaling)
L, tF, bF = sp.symbols('L t_F b_F', positive=True)
E_L = m ** 2 * I_ + I_ * tF / L ** 2 - I_ ** 2 * bF / (8 * sp.pi * L)   # (omega^2+m^2)I >= m^2 I ; -B/2 with B = g^2 I^2 b_F/L (b_F absorbs g^2)
Lstar = sp.solve(sp.diff(E_L, L), L)[0]
Emin = sp.simplify(E_L.subs(L, Lstar))
print('fixed-charge family: E(I,L) =', E_L, ' minimiser L*(I) =', Lstar, ' E_min(I) =', Emin)
print('   -> E_min(I) = m^2 I - c I^3 with c =', sp.simplify(-sp.expand(Emin).coeff(I_, 3)), ' > 0 : unbounded below as I -> infinity (omega -> 0 at fixed N)')
print('   mediator mass does not help: with Yukawa kernel B <= C_mu I^2 the same family gives E ~ m^2 I - c I^2 -> -infinity.')
print('   a repulsive self-interaction + u |Psi|^4 (u>0) adds u I^2 q_F/L^3 which dominates for L -> 0: candidate stabiliser,')
print('   but it is NOT part of the proposed action and must come from the segment dynamics (open).')
print('== 4b. does a repulsive +u|Psi|^4 term cure the collapse?  same family, + u I^2 q_F/L^3')
u_, qF, lam_ = sp.symbols('u q_F ell', positive=True)
f_L = I_ * tF / L ** 2 - I_ ** 2 * bF / (8 * sp.pi * L) + u_ * I_ ** 2 * qF / L ** 3
# large-I scaling L = I^(1/3) ell: dominant balance of -I^2/L against u I^2/L^3
fs = sp.simplify(f_L.subs(L, I_ ** sp.Rational(1, 3) * lam_))
b = bF / (8 * sp.pi)
ell_star = sp.sqrt(3 * u_ * qF / b)
fmin = sp.simplify(fs.subs(lam_, ell_star))
print('   f(I,L) =', f_L, ' with L = I^(1/3) ell:', sp.expand(fs))
print('   optimum ell* = sqrt(3 u q_F/b) =', ell_star, ' -> f_min =', sp.simplify(fmin), ' with coefficient of I^(5/3):', sp.simplify(fmin / I_ ** sp.Rational(5, 3)), ' (negative) => E_min(I) ~ m^2 I - c I^(5/3) -> -infinity')
print('   => |Psi|^4 stabilises small I (L -> 0 is forbidden) but NOT the large-I (omega -> 0) direction; bounded below only on the')
print('      bound-state sector omega in [m/2, m] where I = N/(2 omega) <= N/m, i.e. I is bounded (there E >= m^2 I + f_min(I) is finite).')
print('== 5. walk -> Klein-Gordon dictionary (TraversalClock): omega^2 = theta(Xi)^2/eps^2 + c_low^2 k^2, m_eff(Xi) = theta(Xi)/eps')
th, th0, dth, eps, dXi = sp.symbols('theta theta0 dtheta eps dXi', positive=True)
print('   m_eff^2(Xi) = theta(Xi)^2/eps^2 = theta0^2/eps^2 + 2 theta0 dtheta/eps^2 + ...  <=>  m^2 - g Xi  with  g = -(2 theta0/eps^2) (dtheta/dXi)')
print('   => the Xi-dependent coin angle matches a mass term at homogeneous dispersion level only; the no-go m_g/m_i = theta cot theta <= 1 concerns the pure rest-energy coupling.')

print('== 6. universal coupling: mediator coupled to |Psi|^2 versus coupled to the trace of the total EMT')
r = sp.symbols('omega/m', positive=True)
ratio = sp.simplify(((2 * om ** 2 + m ** 2) * I_ * 2 / 3) / (m ** 2 * I_))   # E / (m^2 I)
print('   coupling g*Xi*|Psi|^2 under a uniform shift dXi: dE = -g dXi * I  -> relative to E:', sp.simplify(1 / ratio.subs(om, r * m)))
for v in (sp.Rational(3, 5), sp.Rational(4, 5), sp.Rational(9, 10), sp.Integer(1)):
    print(f'      omega/m = {v}: E/(m^2 I) = {float(ratio.subs(om, v * m)):.4f}  (|Psi|^2-coupling misses E by {(1 - float(ratio.subs(om, v * m))) * 100:+.1f} %)')
print('   coupling (g/2)*Xi*T^mu_mu instead: dE = -(g/2) dXi * int T^mu_mu = +(g/2) dXi * E  (int T^mu_mu = -E + int sum_i T_ii = -E by Laue)')
print('      -> for this choice and under Laue, the integrated energies scale with the same factor (1 + (g/2) dXi); uniqueness is not shown.')
dm, dp, dX_, Ps, Xi_ = sp.symbols('dPsi dPsib dXi Psi Xi')
Ttrace = sp.simplify(2 * dm * dp + 2 * dX_ ** 2 + 4 * (-dm * dp - m ** 2 * Ps ** 2 + g * Xi_ * Ps ** 2 - sp.Rational(1, 2) * dX_ ** 2))
print('   trace of the KG-Choquard EMT: T^mu_mu =', Ttrace, '  (= -2 dPsi*.dPsi - 4 m^2 |Psi|^2 + 4 g Xi |Psi|^2); its integral is -E.')

print('== 7. Model A: algebraic Xi = segment occupancy (no independent mediator)')
kap, kapP = sp.symbols('kappa kappap', positive=True)
u = sp.symbols('u', positive=True)            # u = |Psi|^2
XiA = kap * u / (1 + kapP * u)
V = -g * XiA * u                               # interaction energy density  (- L_int)
print('   Xi(|Psi|^2) = kappa u/(1+kappap u) <= kappa/kappap  ->  D = 1/(1+Xi) >= 1/(1+kappa/kappap) > 0 : no horizon for any amplitude [HERGELEITET]')
print('   V(u) = -g kappa u^2/(1+kappap u);  bound  -V(u) <= (g kappa/kappap) u  <=>  u^2/(1+kappap u) <= u/kappap  :', sp.simplify(u / kapP - u ** 2 / (1 + kapP * u)) , ' >= 0')
print('   => E >= (omega^2 + m^2) I + T - (g kappa/kappap) I >= (m^2 - g kappa/kappap) I  : bounded below (E >= 0) iff g kappa <= m^2 kappap')
# exact scaling of the saturated interaction under the charge-preserving family f_L = sqrt(I/V) F(x/L), L = lambda^-1: |Psi_L|^2 = lambda^3 F^2
lam_ = sp.symbols('lambda', positive=True)
F2 = sp.symbols('F2', positive=True)
intV = sp.simplify(-g * kap * lam_ ** 3 * F2 ** 2 / (1 + kapP * lam_ ** 3 * F2) )    # integrand after the change of variables (dx = lambda^-3 dX)
print('   saturated interaction along the scaling family: integrand ->', sp.simplify(sp.limit(intV, lam_, sp.oo)), ' as lambda -> infinity  (= -(g kappa/kappap) F^2 : bounded)')
print('   quartic limit kappap -> 0:', sp.simplify(sp.limit(intV, kapP, 0)), ' ~ lambda^3 : the unbounded collapse of section 2 is switched off by the saturation term alone')
print('   coupling: Xi responds to u = |Psi|^2, so the metric source is NOT the energy density; m_g/m_i varies with omega (SSZ-03 No-Go persists in Model A)')
print('      E/I = 2(2 omega^2 + m^2)/3 versus int Xi ~ kappa I for weak fields  ->  universal coupling needs Xi ~ energy density, i.e. the trace coupling of section 5,')
print('      with the saturation of this section as the boundedness mechanism. Both ingredients must come from the walk: occupancy (unitarity) and activity (energy).')

print('== 8. energetic stability against the dilation mode (charge-preserving family f_L = L^-3/2 f(x/L), I fixed)')
L_ = sp.symbols('L', positive=True)
E_L = (om ** 2 + m ** 2) * I_ + T_ / L_ ** 2 - B_ / (2 * L_)       # mediator energy B/2 plus coupling -B = -B/2, scales as 1/L
d1 = sp.simplify(sp.diff(E_L, L_).subs(L_, 1)); d2 = sp.simplify(sp.diff(E_L, L_, 2).subs(L_, 1))
print('   E(L) =', E_L, ';  dE/dL|_1 =', d1, '  -> 0 exactly by the virial identity B = 4T:', sp.simplify(d1.subs(B_, 4 * T_)))
print('   d2E/dL2|_1 =', sp.simplify(d2.subs(B_, 4 * T_)), '  > 0 for T > 0: local MINIMUM along the dilation mode [HERGELEITET]')
N_ = sp.symbols('N', positive=True)
Ew = (2 * om ** 2 + m ** 2) * N_ / (3 * om)
print('   branch slope at fixed N: dE/domega =', sp.simplify(sp.diff(Ew, om)), '  -> sign change at omega = m/sqrt(2): negative below, positive above (slope criteria such as Vakhitov-Kolokolov are literature, NOT checked here)')
print('   open: shape perturbations, second variation of the full functional, dynamic (time-dependent) stability.')

print('== 9. Model A dilation virial identity (symbolic): 2T = 3 int [V(u) - u V\'(u)], u = f^2')
u_ = sp.symbols('u', positive=True)
V_ = -g * kap * u_ ** 2 / (1 + kapP * u_)
print('   V(u) - u V\'(u) =', sp.simplify(V_ - u_ * sp.diff(V_, u_)), '  (= g kappa u^2/(1+kappa\' u)^2 > 0)  [HERGELEITET]')
print('   numeric check in modelA_variational.py: holds to 1e-8 at the interior minima (N >= 1000, g kappa/(m^2 kappa\') >= 0.9)')

print('== 10. Modell B: Xi = Phi(-T^mu_mu) with Phi(u) = kappa u/(1+kappa\' u): which walk densities are Lorentz scalars?')
bt, ga = sp.symbols('beta gamma', real=True)
# boost along x, signature (-,+,+,+): T'^{mu nu} = L L T L^T L^T with L = [[gamma, -gamma*beta],[-gamma*beta, gamma]] (contravariant)
L = sp.Matrix([[ga, -ga * bt], [-ga * bt, ga]])
T2 = sp.Matrix(sp.symbols('T00 T01 T10 T11')).reshape(2, 2)
Tp = sp.simplify(L * T2 * L.T)
print('   boost: T\'00 =', sp.expand(Tp[0, 0]), '  (depends on beta: NOT a scalar)')
print('   trace invariant: g L L^T g^-1 ... check  -(T\'00) + T\'11 =', sp.simplify(-Tp[0, 0] + Tp[1, 1]), '  with gamma^2(1-beta^2)=1:', sp.simplify((-Tp[0, 0] + Tp[1, 1]).subs(ga ** 2, 1 / (1 - bt ** 2))))
print('   -> a scalar coin parameter can couple locally only to |Psi|^2 (occupancy, Model A) or to T^mu_mu (trace, universal);')
print('      T_00 is frame dependent and would break the Lorentz invariance of the continuum limit. Universality therefore FORCES the trace coupling.')
uB = sp.symbols('u', nonnegative=True)            # u = -T^mu_mu (energy-like scalar, Laue: int u = E)
XiB = kap * uB / (1 + kapP * uB)
print('   Modell B: Xi =', XiB, ' <= kappa/kappa\' =', sp.simplify(sp.limit(XiB, uB, sp.oo)), ' -> D = 1/(1+Xi) >= 1/(1+kappa/kappa\') > 0 for every field configuration (pointwise bound, no horizon)')
print('   interaction energy -g int Xi |Psi|^2 >= -(g kappa/kappa\') int |Psi|^2 = -(g kappa/kappa\') I  =>  E >= (m^2 - g kappa/kappa\') I:')
print('   bounded below iff g kappa <= m^2 kappa\'  — same condition as Model A, but now with universal coupling (Xi responds to the energy, not to the charge density).')
print('   open: the implicit equation Xi = Phi(-T^mu_mu(Xi)) (T^mu_mu contains 4 g Xi |Psi|^2), existence/uniqueness of the solution; second variation.')

print('== 11. Model B implicit response: Xi = Phi(A - 4 g Xi f^2), Phi(u) = kappa u/(1+kappa\' u), A = 2(|grad f|^2 - omega^2 f^2) + 4 m^2 f^2')
A_, Xv, fv = sp.symbols('A Xi f2', real=True)
poly = sp.expand(4 * g * kapP * fv * Xv ** 2 - Xv * (1 + kapP * A_ + 4 * g * kap * fv) + kap * A_)   # = 0 after clearing denominators
disc = sp.factor(sp.discriminant(poly, Xv))
print('   quadratic in Xi:', poly)
print('   discriminant =', disc, ' =', sp.expand((1 + kapP * A_ - 4 * g * kap * fv) ** 2 + 16 * g * kap * fv), ' > 0 for g kappa f^2 > 0 [HERGELEITET]')
roots = sp.solve(poly, Xv)
print('   two real roots; physical = smaller one (Xi -> 0 as A, f^2 -> 0); larger root ~ (1+kappa\'A+4g kappa f^2)/(4 g kappa\' f^2) is spurious')
# numeric exploration: is the physical root in [0, kappa/kappa'] and does u stay above the pole -1/kappa'?
import numpy as np
kapv, kapPv, gv = 1.0, 1.0, 0.9
worst_lo, worst_hi, worst_u = 1e9, -1e9, 1e9
for Av in np.linspace(0, 20, 81):
    for f2v in np.linspace(0.01, 20, 81):
        a = 4 * gv * kapPv * f2v; b = -(1 + kapPv * Av + 4 * gv * kapv * f2v); c = kapv * Av
        r = sorted(np.roots([a, b, c]))
        X = float(r[0]); u = Av - 4 * gv * X * f2v
        worst_lo = min(worst_lo, X); worst_hi = max(worst_hi, X); worst_u = min(worst_u, u)
print(f'   grid A in [0,20], f^2 in [0.01,20], g=0.9, kappa=kappa\'=1: physical root Xi in [{worst_lo:+.4f}, {worst_hi:+.4f}] (bound kappa/kappa\' = {kapv / kapPv}); min u = {worst_u:+.4f} (pole at -1/kappa\' = -1)')


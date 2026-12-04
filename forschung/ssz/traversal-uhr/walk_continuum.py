"""Walk -> continuum operator to SECOND order for the reference quantum walk with a position-dependent
coin angle (SSZ line; reference: eigen/ssz/.../ReferenceQuantumWalk.lean, update = transport o onSite).

Reference walk on a chain with spacing a:   psi_new(x) = C(theta(x)) . [psi_0(x - a), psi_1(x + a)]^T,
    C(theta) = cos theta I - i sin theta sigma_x,   theta(x) = tau alpha(x),   a = c tau.
Expand in tau for smooth spinors:  psi_new = psi + tau A psi + tau^2 B psi + O(tau^3), and match with
    exp(-i H_eff tau / hbar) = 1 - i tau H_0/hbar - tau^2 (i H_1/hbar + H_0^2/(2 hbar^2)) + O(tau^3),   H_eff = H_0 + tau H_1 + O(tau^2).
Everything is a symbolic Taylor expansion (no fitting).
Numerical control: lattice update vs the truncated exponential on a smooth test spinor for tau, tau/2, tau/4:
the error with H_0 (+ H_0^2) only is O(tau^2); with the H_1 term it is O(tau^3) — the order improvement is the test of H_1."""
import sympy as sp
import numpy as np

x, tau, c, hbar = sp.symbols('x tau c hbar', positive=True)
a = c * tau
al = sp.Function('alpha')(x)
p0, p1 = sp.Function('psi0')(x), sp.Function('psi1')(x)
sx = sp.Matrix([[0, 1], [1, 0]]); sz = sp.Matrix([[1, 0], [0, -1]]); sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
I2 = sp.eye(2)
th = tau * al
C = sp.expand(sp.cos(th) * I2 - sp.I * sp.sin(th) * sx)
C = sp.Matrix([list(r) for r in sp.series(C, tau, 0, 3).removeO()]) if False else C.applyfunc(lambda e: sp.series(e, tau, 0, 3).removeO().expand())
shifted = sp.Matrix([sp.series(p0.subs(x, x - a), a, 0, 3).removeO(),
                     sp.series(p1.subs(x, x + a), a, 0, 3).removeO()])
step = (C * shifted).applyfunc(lambda e: sp.expand(sp.series(e, tau, 0, 3).removeO()))
A = step.diff(tau).subs(tau, 0)
B = (step.diff(tau, 2).subs(tau, 0) / 2)

def H0_op(f):   # H0 psi = hbar alpha sigma_x psi - i hbar c sigma_z psi'   (from A)
    f = sp.Matrix(f)
    return hbar * al * sx * f - sp.I * hbar * c * sz * sp.Matrix([sp.diff(f[0], x), sp.diff(f[1], x)])
def B_op(f):    # B psi = c^2/2 psi'' - i c alpha sigma_x D psi' - alpha^2/2 psi,  D = diag(-1, 1)
    f = sp.Matrix(f)
    Dp = sp.Matrix([-sp.diff(f[0], x), sp.diff(f[1], x)])
    return c ** 2 / 2 * sp.Matrix([sp.diff(f[0], x, 2), sp.diff(f[1], x, 2)]) - sp.I * c * al * sx * Dp - al ** 2 / 2 * f
def H1_op(f):   # from  -i H1/hbar - H0^2/(2 hbar^2) = B  ->  H1 = i hbar B + i H0^2/(2 hbar)
    f = sp.Matrix(f)
    return sp.I * hbar * B_op(f) + sp.I / (2 * hbar) * H0_op(H0_op(f))

g = sp.Matrix([sp.Function('chi0')(x), sp.Function('chi1')(x)])
H0g, H1g, H02g = H0_op(g), H1_op(g), H0_op(H0_op(g))
symm = H0_op(H1g) + H1_op(H0g)
alp = sp.diff(al, x)
print('== Walk -> continuum operator (reference update = transport o onSite, C(theta) = cos t I - i sin t sigma_x, theta(x) = tau alpha(x), a = c tau)')
Achi = step.subs({sp.Function('psi0'): sp.Function('chi0'), sp.Function('psi1'): sp.Function('chi1')}).diff(tau).subs(tau, 0)
chkA = sp.simplify(Achi + sp.I / hbar * H0g)
print('check  A chi + (i/hbar) H0 chi =', [sp.simplify(e) for e in chkA], ' (must be [0, 0])')
print('H0 chi =', [sp.simplify(e) for e in H0g])
print('   => H0 = hbar alpha sigma_x - i hbar c sigma_z d/dx      [README: H/hbar = alpha sigma_x - c k sigma_z]')
H1_expected = sp.I * hbar * c * al * sy * sp.Matrix([sp.diff(g[0], x), sp.diff(g[1], x)]) + sp.I * hbar * c / 2 * alp * sy * g
chk1 = sp.simplify(H1g - H1_expected)
print('H1 chi =', [sp.simplify(e) for e in H1g])
print('check  H1 = i hbar c alpha sigma_y d/dx + (i hbar c/2) alpha\' sigma_y :', [sp.simplify(e) for e in chk1], ' (must be [0, 0])')
H02_expected = hbar ** 2 * (al ** 2 * g - c ** 2 * sp.Matrix([sp.diff(g[0], x, 2), sp.diff(g[1], x, 2)])) + hbar ** 2 * c * alp * sy * g
chk2 = sp.simplify(H02g - H02_expected)
print('H0^2 chi =', [sp.simplify(e) for e in H02g])
print('check  H0^2 = hbar^2 (alpha^2 - c^2 d^2/dx^2) + hbar^2 c alpha\' sigma_y :', [sp.simplify(e) for e in chk2], ' (must be [0, 0])')
print('H0 H1 + H1 H0 chi =', [sp.simplify(e) for e in symm])

# ---------------- numerical control ----------------
print('== numerical control: lattice update vs truncated exponential, alpha(x) = 0.8 + 0.5 tanh(x/1.7), c = hbar = 1, Gaussian test spinor')
xs = sp.symbols('xs'); a0, a1, L, cf = sp.Rational(8, 10), sp.Rational(1, 2), sp.Rational(17, 10), 1.0
al_s = a0 + a1 * sp.tanh(xs / L); alp_s = sp.diff(al_s, xs)
ex = sp.exp(-xs ** 2 / 2)
psi_s = sp.Matrix([ex * (1 + sp.Rational(3, 10) * xs), sp.I * ex * (1 - sp.Rational(1, 5) * xs)])
def H0s(f):  return al_s * sx * f - sp.I * cf * sz * sp.Matrix([sp.diff(f[0], xs), sp.diff(f[1], xs)])
H0p = H0s(psi_s); H02p = H0s(H0p)
H1p = sp.I * cf * al_s * sy * sp.Matrix([sp.diff(psi_s[0], xs), sp.diff(psi_s[1], xs)]) + sp.I * cf / 2 * alp_s * sy * psi_s
lam = lambda M: sp.lambdify(xs, M, 'numpy')
f_psi, f_H0, f_H02, f_H1, f_al = lam(psi_s), lam(H0p), lam(H02p), lam(H1p), lam(al_s)
def col(f, xv):  return np.asarray(f(np.asarray(xv, dtype=float)), dtype=complex).reshape(-1)[:2]
sx_ = np.array([[0, 1], [1, 0]], complex)
def lattice_step(xv, tv):
    av = cf * tv; thv = tv * float(f_al(xv)); Cm = np.cos(thv) * np.eye(2) - 1j * np.sin(thv) * sx_
    pm = col(f_psi, xv - av); pp = col(f_psi, xv + av)
    return Cm @ np.array([pm[0], pp[1]])
pts = np.array([-0.9, -0.2, 0.0, 0.35, 1.1])
errs = {}
for tv in (0.2, 0.1, 0.05, 0.025):
    e1, e2, e3 = [], [], []
    for xi in pts:
        p = col(f_psi, xi); lat = lattice_step(xi, tv)
        t1 = p - 1j * tv * col(f_H0, xi)
        t2 = t1 - tv ** 2 / 2 * col(f_H02, xi)
        t3 = t2 - 1j * tv ** 2 * col(f_H1, xi)
        e1.append(np.linalg.norm(lat - t1)); e2.append(np.linalg.norm(lat - t2)); e3.append(np.linalg.norm(lat - t3))
    errs[tv] = (max(e1), max(e2), max(e3))
    print(f'   tau={tv:.3f}:  max|U psi - (1 - i tau H0)|            = {max(e1):.3e}')
    print(f'               max|U psi - (1 - i tau H0 - tau^2 H0^2/2)| = {max(e2):.3e}')
    print(f'               max|U psi - (... - i tau^2 H1)|           = {max(e3):.3e}')
ts = sorted(errs, reverse=True)
print('== ratios when tau halves (expect ~4 for the O(tau^2) errors, ~8 for the O(tau^3) error):')
for i in range(len(ts) - 1):
    r = [errs[ts[i]][k] / errs[ts[i + 1]][k] for k in range(3)]
    print(f'   tau {ts[i]:.3f} -> {ts[i+1]:.3f}:  H0-only {r[0]:.2f}   +H0^2 {r[1]:.2f}   +H1 {r[2]:.2f}')
ok = all(abs(errs[ts[i + 1]][2] / errs[ts[i]][2] - 1 / 8) < 0.06 for i in range(len(ts) - 1))
print('ORDER_CHECK (+H1 error ~ tau^3):', 'PASS' if ok else 'FAIL')

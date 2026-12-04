"""Local Taylor check for ReferenceQuantumWalk.update = transport(onSite psi).

Test both orderings on a nonconstant coin. The reversed ordering is a
negative control for the published reference, not a non-unitary scheme.
The continuum Dirac-action identities refer to an additional model only.
"""
import numpy as np
import sympy as sp

X = sp.Matrix([[0, 1], [1, 0]])
Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
Z = sp.diag(1, -1)


def require(condition, name):
    if not condition:
        raise AssertionError(name)
    print(name, 'PASS')


def symbolic():
    x, t = sp.symbols('x t', real=True)
    c, h, tau = sp.symbols('c h tau', positive=True)
    psi = sp.Matrix([sp.Function(name)(t, x) for name in ('u', 'v')])
    alpha = sp.Function('alpha', real=True)(t, x)
    coin = sp.cos(tau * alpha) * sp.eye(2) - sp.I * sp.sin(tau * alpha) * X

    def shift(f):
        return sp.Matrix([f[0].subs(x, x - c * tau), f[1].subs(x, x + c * tau)])

    def h0(f):
        return h * (alpha * X * f - sp.I * c * Z * f.diff(x))

    h01, h02 = h0(psi), h0(h0(psi))
    h1 = -sp.I * h * c * Y * (alpha * psi.diff(x) + alpha.diff(x) * psi / 2)
    for label, step, sign in (('S_C', shift(coin * psi), 1), ('C_S', coin * shift(psi), -1)):
        checks = [step.subs(tau, 0) - psi,
                  step.diff(tau).subs(tau, 0) + sp.I * h01 / h,
                  step.diff(tau, 2).subs(tau, 0) / 2 + h02 / (2 * h**2) + sign * sp.I * h1 / h]
        require(all(sp.simplify(v) == 0 for mat in checks for v in mat), label + '_TAYLOR_ORIGINAL')
    expected = h**2 * (alpha**2 * psi - c**2 * psi.diff(x, 2) + c * alpha.diff(x) * Y * psi)
    require(all(sp.simplify(v) == 0 for v in h02 - expected), 'H0_SQUARED_MASS_GRADIENT')

    # With c=h=1, gamma^0=X, gamma^1=X Z. K is the symmetric kinetic term.
    # bar psi and psi are independent variables in the variation.
    xi = sp.Function('xi', real=True)(t, x)
    a = sp.Function('a', real=True)
    bar = sp.Matrix([[sp.Function(name)(t, x) for name in ('bu', 'bv')]])
    gammas = (X, X * Z)
    coords = (t, x)
    kinetic = sp.I / 2 * sum((bar * g * psi.diff(s) - bar.diff(s) * g * psi)[0]
                             for g, s in zip(gammas, coords))
    density = (bar * psi)[0]
    lag = kinetic - a(xi) * density
    el = sp.Matrix([sp.diff(lag, b) - sum(sp.diff(lag, b.diff(s)).diff(s) for s in coords) for b in bar])
    target = sp.I * (X * psi.diff(t) + X * Z * psi.diff(x)) - a(xi) * psi
    require(all(sp.simplify(v) == 0 for v in el - target), 'DIRAC_ACTION_VARIATION')
    require(sp.simplify(sp.diff(lag, xi) + sp.diff(a(xi), xi) * density) == 0, 'DIRAC_SCALAR_SOURCE')
    adj = sp.I * (bar.diff(t) * X + bar.diff(x) * X * Z) + a(xi) * bar
    trace_offshell = kinetic - 2 * lag
    require(sp.simplify(trace_offshell - a(xi) * density + ((bar * el)[0] - (adj * psi)[0]) / 2) == 0,
            'DIRAC_TRACE_ON_SHELL')


def numerical():
    x = sp.symbols('x', real=True)
    a = sp.Rational(4, 5) + sp.tanh(x / sp.Rational(17, 10)) / 2
    f = sp.exp(-x*x/2) * sp.Matrix([1 + 3*x/10, sp.I * (1 - x/5)])

    def h0(g):
        return a * X * g - sp.I * Z * g.diff(x)

    f0 = h0(f)
    f1 = -sp.I * Y * (a * f.diff(x) + a.diff(x) * f / 2)
    af = sp.lambdify(x, a, 'numpy')
    functions = [sp.lambdify(x, g, 'numpy') for g in (f, f0, h0(f0), f1)]
    xn = np.asarray(X, dtype=complex)

    def col(g, z):
        return np.asarray(g(z), dtype=complex).reshape(2)

    errors = []
    for dt in (0.2, 0.1, 0.05, 0.025):
        def on_site(z):
            coin = np.cos(dt * af(z)) * np.eye(2) - 1j * np.sin(dt * af(z)) * xn
            return coin @ col(functions[0], z)

        local = []
        for z in (-0.9, -0.2, 0.0, 0.35, 1.1):
            exact = np.array([on_site(z - dt)[0], on_site(z + dt)[1]])
            p, q, sq, corr = (col(g, z) for g in functions)
            base = p - 1j * dt * q - dt**2 * sq / 2
            local.append([np.linalg.norm(exact - base + 1j * dt**2 * corr),
                          np.linalg.norm(exact - base - 1j * dt**2 * corr)])
        row = np.max(local, axis=0)
        errors.append(row)
        print(f'tau={dt:.3f}: reference sign {row[0]:.6e}, reversed sign {row[1]:.6e}')
    ratios = np.asarray(errors[:-1]) / errors[1:]
    print('halving ratios (reference, reversed):', ratios.round(3).tolist())
    require(np.all((7.5 < ratios[:, 0]) & (ratios[:, 0] < 8.5)), 'REFERENCE_CUBIC')
    require(np.all((3.7 < ratios[:, 1]) & (ratios[:, 1] < 4.3)), 'REVERSED_SIGN_QUADRATIC')


if __name__ == '__main__':
    symbolic()
    numerical()

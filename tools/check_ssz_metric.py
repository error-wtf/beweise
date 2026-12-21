"""Lokale Metrikrekonstruktion. Ausführen mit Python 3 und SymPy."""
from sympy import Matrix, diag, diff, expand, eye, hessian, ones, simplify, sin, sqrt, symbols, zeros


def equal(left, right, label):
    residual = (left - right).applyfunc(simplify)
    if residual != zeros(*left.shape):
        raise AssertionError(f"{label}: {residual}")


def reconstruct(F, v, A, mass, c):
    """F ist das Quadrat der Uhrenrate, p der kanonische Impuls."""
    rest = dict.fromkeys(v, 0)
    D = sqrt(F)
    gradient = Matrix([diff(D, x) for x in v])
    momentum = -mass * c**2 * gradient
    inertia = A / mass * momentum.jacobian(v).subs(rest)
    clock = -c**2 / 2 * hessian(F, list(v)).subs(rest)
    return inertia, clock, gradient.subs(rest)


def check():
    A, mass, c, k = symbols("A m c k", positive=True)
    v = Matrix(symbols("v:3"))
    J = Matrix(4, 3, symbols("j:12"))
    P = eye(4) - ones(4) / 4
    equal(P * P, P, "Projektion")
    equal(P * ones(4, 1), zeros(4, 1), "Gemeinsame Phase")
    G = (k**2 * J.T * P * J / 4).applyfunc(expand)
    pairs = sum(((J.row(i) - J.row(j)).T * (J.row(i) - J.row(j))
                 for i in range(4) for j in range(i)), zeros(3))
    equal(G, k**2 * pairs / 16, "Paarweise Phasendifferenzen")
    a, b, d, e, f, g = symbols("a b d e f g")
    H = Matrix([[a, b, d], [b, e, f], [d, f, g]])
    r = Matrix(symbols("r:3"))
    F = A**2 + 2*A*r.dot(v) - v.dot(H*v)/c**2 + symbols("z")*v[0]*v[1]*v[2]
    M, C, gradient = reconstruct(F, v, A, mass, c)
    equal(gradient, r, "Uhrengradient")
    equal(C, H, "Hesse-Matrix")
    equal(M - C, c**2 * r * r.T, "Stationäre Korrektur")
    equal(M.subs(dict.fromkeys(r, 0)).subs(dict(zip(H, G))), G, "Statische Wirkung")

    # Kerr in Boyer-Lindquist-Koordinaten mit x⁰ = ct, μ = GM/c².
    R, mu, spin, theta = symbols("R mu a_K theta", positive=True)
    rho2 = R**2 + spin**2 * (1 - sin(theta)**2)
    delta = R**2 - 2*mu*R + spin**2
    lapse2 = 1 - 2*mu*R/rho2
    cross = -2*mu*R*spin*sin(theta)**2/rho2
    spatial = diag(rho2/delta, rho2,
                   (R**2 + spin**2 + 2*mu*R*spin**2*sin(theta)**2/rho2)*sin(theta)**2)
    correction = diag(0, 0, cross**2/lapse2)
    # A² = -g₀₀ > 0. Der Zusatzterm betrifft nur den Azimut.
    shift = Matrix([0, 0, -cross/(A*c)])
    equal((M-C).subs(dict(zip(r, shift))).applyfunc(simplify).subs(A**2, lapse2),
          correction, "Kerr")
    equal((spatial + correction).subs(spin, 0),
          diag(1/(1-2*mu/R), R**2, R**2*sin(theta)**2), "Schwarzschild")
    # Isotroper Schwarzschild-Radius: lineare PPN-Koeffizienten.
    u = symbols("u")
    if diff((1+u/2)**4, u).subs(u, 0) != 2:
        raise AssertionError("PPN γ = 1 im GR-Referenzfall")
    print("OK: Phasenprojektion, Uhr, Impuls, Kerr, Schwarzschild und PPN-Referenz")


if __name__ == "__main__":
    check()

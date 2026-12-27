#!/usr/bin/env python3
"""SSZ M1: normalized radial vacuum exterior, not a stellar existence proof.

w = GM/(c^2 rho), L = ell*c^2/(GM), p = -dy/dw,
P = p + 2 L^2 exp(2y) w^4 p^3.
Initial data at infinity: y(0)=0, P(0)=1.
Events are the first inward crossings only on 0 <= w <= 1.5.
No observed event on this finite interval is not a global exclusion.
Numerical integration, not interval certification; no observational fitting.
"""
import numpy as np
from scipy.integrate import solve_ivp

LSTAR = 2.7124744254
VALUES = [0., .1, .5, 1., 2., LSTAR, 3., 4., 5., 10.]
WMAX = 1.5


def p_of(w, y, P, L):
    A = 2 * L**2 * np.exp(2*y) * w**4
    if A < 1e-20:
        return P
    # Unique real root of p + A*p**3 = P.
    return 2/np.sqrt(3*A)*np.sinh(np.arcsinh(1.5*np.sqrt(3*A)*P)/3)


def run(L, method, rtol, atol, max_step):
    def rhs(w, s):
        y, P = s
        p = p_of(w, y, P, L)
        return [-p, -L**2*np.exp(2*y)*w**4*p**4]

    def state(w, s):
        y, P = s
        p = p_of(w, y, P, L)
        q = w*p
        b = L*np.exp(y)*w*w*p
        F = (1+b*b*(3*q-2))/(1+6*b*b)
        return y, q, F

    def photon(w, s):
        return state(w, s)[1]-.5
    photon.direction = 1
    photon.terminal = False

    def marginal(w, s):
        _, q, F = state(w, s)
        return 2*(1-q)*(1-2*q)-F
    marginal.direction = -1
    marginal.terminal = False

    sol = solve_ivp(rhs, (0, WMAX), [0, 1], events=[photon, marginal],
                    method=method, rtol=rtol, atol=atol, max_step=max_step)
    if not sol.success:
        raise RuntimeError(sol.message)
    result = []
    for i in range(2):
        if not len(sol.t_events[i]):
            result.append(None)
            continue
        w = sol.t_events[i][0]
        y, q, F = state(w, sol.y_events[i][0])
        # Marginal massive orbit meaningful only for 0 < q < 1/2.
        if i == 1 and not 0 < q < .5:
            result.append(None)
            continue
        result.append((w, np.exp(-y)/w, np.exp(-2*y)/w,
                       np.sqrt(F) if F > 0 else np.nan))
    return result


def main():
    print('L, R_ph/mu, impact_ph/mu, R_marginal/mu, Lambda_ph/Omega_ph')
    for L in VALUES:
        a = run(L, 'RK45', 3e-12, 3e-14, .005)
        b = run(L, 'DOP853', 1e-10, 1e-12, .01)
        for x, y in zip(a, b):
            assert (x is None) == (y is None)
            if x is not None:
                np.testing.assert_allclose(x, y, rtol=2e-7, atol=2e-9, equal_nan=True)
        ph, ms = a
        vals = [ph[1] if ph else None, ph[2] if ph else None,
                ms[1] if ms else None, ph[3] if ph else None]
        print(f'{L:.10g}, '+', '.join('not found' if v is None else f'{v:.9f}' for v in vals))


if __name__ == '__main__':
    main()

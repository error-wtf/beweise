"""Descriptive binary64 stability study. No interval enclosure."""
from math import exp, isfinite
from scipy.integrate import solve_ivp

def rhs(t, q):
    z = exp(2*t)
    return q*(1+z*(3*q-2))/(2-q+z*(4-3*q))

def run(start, end, tol, method):
    init = 2/3-exp(-2*start)/9
    sol = solve_ivp(rhs, (start,end), [init], method=method, rtol=tol,
                    atol=tol*1e-10, max_step=.25)
    assert sol.success and sol.t[-1] == end
    assert all(0 < q < 2/3 for q in sol.y[0])
    length = exp(end)/sol.y[0,-1]**2
    assert isfinite(length)
    return length

if __name__ == '__main__':
    print('method start end tolerance L 1/L')
    for method in ('DOP853','RK45'):
        for start in (4,8,12):
            for tol in (1e-9,1e-12):
                for end in (-20,-25,-30,-40,-50):
                    L = run(start,end,tol,method)
                    print(method,start,end,tol,f'{L:.12f}',f'{1/L:.12f}')
                    if end <= -30:
                        assert abs(L-2.712474)<2e-6

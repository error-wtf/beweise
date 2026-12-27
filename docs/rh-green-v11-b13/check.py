"""Interval sanity checks on the actual log spline. Run with python-flint 0.9.0."""
from math import gcd, isqrt
from flint import arb, ctx
ctx.prec = 192
a = (arb(5)/4).log()/4

def require(test):
    if not test:
        raise ArithmeticError('B13 regression')

def check(X):
    N = 5*X//4
    H = isqrt(N)
    D = 0
    while (D+1)**3 <= X:
        D += 1
    mu = [1]*(N+1)
    for p in range(2, N+1):
        if mu[p] == 1 and all(p%d for d in range(2,isqrt(p)+1)):
            for n in range(p,N+1,p):
                mu[n] *= -1
            for n in range(p*p,N+1,p*p):
                mu[n] = 0
    values = [arb(0)]*(N+1)
    for n in range(X+1,N+1):
        if 4*n == 5*X:
            continue
        t = (arb(n)/X).log()
        for j,c in enumerate([1,-4,6,-4,1]):
            u = t-j*a
            require(u>0 or u<0)
            if u>0:
                values[n] += c*u*u/2
    T = sum(mu[n]*values[n]/n for n in range(X,N+1))
    K = {}
    total = arb(0)
    for d in range(1,H+1):
        for e in range(1,H+1):
            t = d*e
            if t not in K:
                K[t] = sum((values[m*t]/m for m in range(1,N//t+1)),arb(0))
                require(abs(K[t]) < (arb(t)/X)**3)
            total += mu[d]*mu[e]*K[t]/t
    require((T+total).contains(0) and abs(T+total)<arb('1e-40'))
    for Q in (0,1,3):
        sparse = 0
        core = arb(0)
        for d in range(1,H+1):
            for e in range(1,H+1):
                if max(d,e)<=Q*gcd(d,e):
                    sparse += 1
                elif min(d,e)>D:
                    core += mu[d]*mu[e]*K[d*e]/(d*e)
        require(sparse <= 2*Q*H)
        bound = 2*(arb(D)*H/X)**3 + sparse*arb(H)**4/X**3
        require(abs(T+core)<bound)
    print('X',X,'H',H,'D',D,'distinct kernels',len(K),'OK')
for x in [100,400,1024,10000]:
    check(x)

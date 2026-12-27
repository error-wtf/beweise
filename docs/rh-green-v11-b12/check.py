"""Finite exact regressions. The analytic input is not inferred from samples."""
from fractions import Fraction as Q
from math import prod, factorial
from itertools import combinations

def require(test):
    if not test:
        raise ValueError("B11–12 regression")

P = [p for p in range(2, 101) if all(p % i for i in range(2, p))]
def mu(n):
    return 0 if any(n % (p*p) == 0 for p in P) else (-1)**sum(n%p == 0 for p in P)
def W(x):
    return x-1 if 1 <= x <= Q(5,4) else 0  # rational support fixture only
def T(x):
    return sum(Q(mu(n),n)*W(n/x) for n in range(1, int(5*x/4)+1))
for X in map(Q, range(1,81)):
    top = int(5*X/4)
    small = [p for p in P if p*p <= top]
    S = sum(Q((-1)**k,prod(u))*W(prod(u)/X)
            for k in range(len(small)+1) for u in combinations(small,k))
    L = -sum(T(X/p)/p for p in P if top < p*p and p <= top)
    require(T(X) == S+L)
for n in range(20):
    for t in range(-4, 21):
        a = sum(Q(t**j,12**(j+1)) for j in range(n))
        if t <= 6:
            require(abs(Q(1,12-t)-a) <= 2*Q(abs(t)**n,12**(n+1)))
        if t >= 4:
            require(abs(a) <= Q(3,2)*(3**n-1)*Q(t**n,12**(n+1)))
    require(factorial(2*n+5) == (2*n+5)*(2*n+4)*factorial(2*n+3))
r = Q(4,5)
require((1+r)*(2+r)/(8*(2-r)) == Q(21,40))
require(1-r/2-r*Q(21,40) == Q(9,50))
print("80 splits, 500 kernel cases, 20 ratios, disk constants OK")

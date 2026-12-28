"""Finite two-cutoff test. Run with Python 3 and NumPy, without -O."""
from math import comb, log
from fractions import Fraction
import numpy as np
if not __debug__:
    raise RuntimeError("Enable assertions")

def run(N, order):
    a=log(1.25)/4
    mu=np.ones(N+1,dtype=int)
    largest=np.ones(N+1,dtype=int)
    for p in range(2,N+1):
        if largest[p]==1:
            largest[p::p]=p
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    n=np.flatnonzero(mu[1:])+1
    t=np.log(n)
    knots=np.unique((t[:,None]-np.arange(5)*a).ravel())
    u,w=np.polynomial.legendre.leggauss(order)
    half=np.diff(knots)/2
    x=(knots[:-1,None]+half[:,None]*(1+u)).ravel()
    weight=(half[:,None]*w).ravel()
    def F(y,limit,s,x):
        f=np.zeros_like(x)
        for k,r in zip(n,t):
            if k>limit or largest[k]>y: continue
            idx=(r>=x)&(r-4*a<=x)
            z=r-x[idx]
            W=sum((-1)**j*comb(4,j)*np.maximum(z-j*a,0)**2 for j in range(5))/(2*a**4)
            f[idx]+=mu[k]*float(k)**(-s)*np.exp(-(1-s)*z)*W
        return f
    def inner(f,g):
        return np.sum(weight*f*g)
    s=.625
    f=F(1,N,s,x)
    e=inner(f,f)
    mutations=0
    for p in n[1:]:
        if largest[p]!=p: continue
        r=float(p)**(-s)
        g=F(p-1,Fraction(N,int(p)),s,x-log(p))
        new=F(p,N,s,x)
        np.testing.assert_allclose(new,f-r*g,atol=2e-10,rtol=1e-10)
        e+=r*r*inner(g,g)-2*r*inner(f,g)
        if inner(new-f-r*g,new-f-r*g)>1e-6: mutations+=1
        f=new
    np.testing.assert_allclose(e,inner(f,f),rtol=1e-11)
    assert mutations==sum(largest[k]==k for k in n[1:])
    c=F(N,N,.5,x)
    np.testing.assert_allclose(f,c*np.exp(-.125*x),atol=2e-10)
    return [inner(c,c),e]

if __name__=='__main__':
    for N in (1,2,6,30,64,128):
        v=run(N,12)
        np.testing.assert_allclose(v,run(N,8),rtol=1e-10)
        print(N,*map(float,v))

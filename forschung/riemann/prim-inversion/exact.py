"""Finite signed coefficient tests, independent of the test kernel, including floors."""
from fractions import Fraction as F
from functools import cache
from math import gcd, comb, isqrt
from collections import defaultdict
from sympy import mobius

@cache
def mu(n): return int(mobius(n))

def rectangle(d,A,B):
    out=defaultdict(F)
    for r in range(1,int(A)+1):
        for s in range(1,int(B)+1):
            if gcd(r,s)==1 and gcd(r*s,d)==1: out[r*s]+=F(mu(r)*mu(s),r*s)
    return out

def add(out,v,k,c):
    for n,w in v.items():out[k*n]+=c*w

def clean(x):return {k:v for k,v in x.items() if v}

def test():
    count=0
    for A,B in [(0,13),(1,47),(F(21,2),19),(F(69,2),F(27,2)),(35,35),(F(17,2),1)]:
        direct=defaultdict(F); group=defaultdict(F)
        for a in range(1,int(A)+1):
            for b in range(1,int(B)+1): direct[a*b]+=F(mu(a)*mu(b),a*b)
        for d in range(1,int(min(A,B))+1): add(group,rectangle(d,F(A)/d,F(B)/d),d*d,F(mu(d)**2,d*d))
        assert clean(direct)==clean(group)
        for d in (1,2,3,6,35):
            for p in (2,3,5,7,11):
                if d%p==0:continue
                terms=defaultdict(F);j=0
                while p**j<=A*B:
                    for i in range(j+1):
                        add(terms,rectangle(d,F(A)/p**i,F(B)/p**(j-i)),p**j,F(comb(j,i),p**j))
                    j+=1
                assert clean(terms)==clean(rectangle(d*p,A,B));count+=1
    print('PASS 6 GCD boxes and',count,'prime inversions, all product coefficients exactly')
if __name__=='__main__':test()

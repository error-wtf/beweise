"""Independent bivariate divisor-convolution test, including repeated prime powers."""
from math import gcd,comb
from sympy import divisors, factorint, mobius
from functools import cache
@cache
def weight(u,v,P):
 a,b=factorint(u),factorint(v)
 if a.keys()!=b.keys() or gcd(u,P)!=1:return 0
 return __import__('math').prod(comb(i+b[p]-2,i-1) for p,i in a.items())
@cache
def seed(a,b,P):return int(mobius(a)*mobius(b)) if P%gcd(a,b)==0 else 0
n=0
for P in (1,6,30):
 for a in range(1,65):
  for b in range(1,55):
   got=sum(weight(u,v,P)*seed(a//u,b//v,P) for u in divisors(a) for v in divisors(b))
   assert got==mobius(a)*mobius(b); n+=1
print('PASS simultaneous signed prime recombination:',n,'individual coefficient pairs')

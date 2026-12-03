"""Independent grouped small-prime test, comparing integer coefficients at every product."""
from collections import Counter
from math import gcd
from exact import mu

def box(d,P,A,B):
 c=Counter()
 for a in range(1,A+1):
  for b in range(1,B+1):
   if P%gcd(a,b)==0 and gcd(a*b,d)==1:c[a*b]+=mu(a)*mu(b)
 return c

def test():
 count=0
 for A,B in [(0,13),(1,23),(17,31),(65,65),(120,16)]:
  direct=Counter()
  for a in range(1,A+1):
   for b in range(1,B+1):direct[a*b]+=mu(a)*mu(b)
  for P in [1,6,30,210]:
   combined=Counter();seed=Counter()
   for d in range(1,min(A,B)+1):
    if gcd(d,P)==1 and mu(d):
     for m,k in box(d,P,A//d,B//d).items():combined[m*d*d]+=k
    if P%d==0:
     for m,k in box(d,1,A//d,B//d).items():seed[m*d*d]+=k
   assert combined==direct and seed==box(1,P,A,B);count+=1
 print('PASS',count,'grouped small-prime boxes: complete bilinear sum and seed decomposition, every coefficient')
if __name__=='__main__':test()

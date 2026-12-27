"""Static areal metric in geometrical units. Direct coordinate contraction."""
from sympy import symbols, Function, diag, sin, simplify, trigsimp, diff
t,r,h,p=symbols('t r theta phi',positive=True)
A=Function('A')(r)
coords=(t,r,h,p)
g=diag(-A,1/A,r*r,r*r*sin(h)**2)
inv=g.inv()
I=range(4)
def D(f,i):return diff(f,coords[i])
G={(a,b,c):trigsimp(inv[a,a]*(D(g[a,c],b)+D(g[a,b],c)-D(g[b,c],a))/2)
   for a in I for b in I for c in I}
R={(a,b,c,d):simplify(D(G[a,b,d],c)-D(G[a,b,c],d)+sum(
    G[a,c,i]*G[i,b,d]-G[a,d,i]*G[i,b,c] for i in I))
   for a in I for b in I for c in I for d in I}
Ric={(b,d):simplify(inv[b,b]*sum(R[a,b,a,d] for a in I)) for b in I for d in I}
trace=sum(Ric[i,i] for i in I)
K=sum(g[a,a]*inv[b,b]*inv[c,c]*inv[d,d]*v**2 for (a,b,c,d),v in R.items())
B=diff(A,r)
C=diff(B,r)
rho=(1-A-r*B)/r**2
pt=C/2+B/r
def zero(x):
    if simplify(x)!=0:raise ValueError(x)
for b,d in Ric:
    zero(Ric[b,d]-(trace/2+(-rho if b<2 else pt) if b==d else 0))
zero(K-C**2-4*(B/r)**2-4*((1-A)/r**2)**2)
zero(-diff(rho,r)-2*(pt+rho)/r)
L2=r**3*B/(2*A-r*B)
zero(diff(L2,r)-2*r**2*(3*A*B+r*A*C-2*r*B**2)/(2*A-r*B)**2)
F=Function('F')(r)
zero(L2.subs(A,1/F**2).doit()+r**3*diff(F,r)/(F+r*diff(F,r)))
print('Einstein 16/16, Kretschmann, conservation and orbit derivatives OK')

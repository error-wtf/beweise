"""Independent endpoint/PPN/geometry/observation controls, exact symbolic operations."""
import sympy as s
from fractions import Fraction
from math import comb
x,t,h,y,a,b,beta=s.symbols('x t h y a b beta',real=True)
w=6*t**5-15*t**4+10*t**3
f,g=s.Function('f')(t),s.Function('g')(t)
for k in range(3):
    blend=(1-w)*f+w*g
    for end in (0,1):
        assert s.simplify(s.diff(blend-(f if end==0 else g),t,k).subs(t,end))==0
assert s.diff(w,t,3).subs(t,0)==60
assert s.diff(3*t**2-2*t**3,t,2).subs(t,0)==6
# Independent six-basis route, rather than the producer's monomial coefficient solver.
L=s.symbols('L:3'); R=s.symbols('R:3')
H=sum(u*v for u,v in zip(L+R,(1-10*t**3+15*t**4-6*t**5,t-6*t**3+8*t**4-3*t**5,
 (t**2-3*t**3+3*t**4-t**5)/2,10*t**3-15*t**4+6*t**5,-4*t**3+7*t**4-3*t**5,(t**3-2*t**4+t**5)/2)))
for k in range(3):
 assert s.diff(H,t,k).subs(t,0)==L[k] and s.diff(H,t,k).subs(t,1)==R[k]
assert s.simplify(H.subs(dict(zip(L+R,(0,0,0,1,1,0)))).subs(t,s.Rational(1,2)))==s.Rational(11,32)
# Weak rational tail: this coordinate is exact on the exterior; interior continuation does not enter.
U=s.symbols('U'); W=s.LambertW(U).series(U,0,3).removeO()
assert s.series(W*s.exp(W)-U,U,0,3).removeO()==0
AA=s.series((1+W)**(-2),U,0,3).removeO(); BB=s.series(s.exp(2*W),U,0,2).removeO()
assert s.expand(AA-(1-2*U+5*U**2))==0 and BB==1+2*U
# Flow two-block exact pullback; Minkowski radial null coordinate slopes are not local speeds in shifted charts.
D,c=s.symbols('D c',positive=True); T=s.Matrix([[1,-beta/(c*D**2)],[0,1]])
G=s.diag(-c**2*D**2,D**-2); P=T.T*G*T
assert s.simplify(P[1,1].subs(beta**2,1-D**2))==1 and T.det()==1
assert P[0,1]==beta*c and P.det()==-c**2
# Ricci/Kretschmann controls in the reciprocal areal class.
r,M,lam=s.symbols('r M lam',positive=True)
def inv(A):
 d=s.diff(A,r); dd=s.diff(d,r)
 return -dd-4*d/r+2*(1-A)/r**2, dd**2+4*(d/r)**2+4*((1-A)/r**2)**2
for A,Rv,Kv in [(s.Integer(1),0,0),(1-2*M/r,0,48*M*M/r**6),(1-lam*r*r/3,4*lam,8*lam**2/3)]:
 R0,K0=inv(A); assert s.simplify(R0-Rv)==s.simplify(K0-Kv)==0
A=(2-s.exp(-lam/r))**-2
assert s.limit(A,r,0,dir='+')==s.Rational(1,4)
# Direct finite branch derivatives with a flat exponential at r=0.
assert s.limit(r*s.diff(A,r),r,0,dir='+')==0
assert s.limit(r**2*s.diff(A,r,2),r,0,dir='+')==0
# JIF sum channel, common Schumann rescaling, exact two-sided fair sign test.
row=s.ones(1,4); assert len(row.nullspace())==3
assert Fraction(2*(comb(67,66)+comb(67,67)),2**67)==Fraction(136,2**67)
assert s.cancel(1/(1-beta)-1/(1+beta)-2*beta/(1-beta**2))==0
print('exact: jets and distinct blend, isotropic PPN, flow, three curvature references, canonical centre, rank and sign test')

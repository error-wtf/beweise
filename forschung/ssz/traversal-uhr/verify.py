"""Exact checks; no dispersion fit."""
import sympy as s
x,y,t=s.symbols('x y t',real=True,positive=True); z=s.sqrt(x*x+y*y)
C=s.Matrix([[s.cos(x),-s.I*s.sin(x)],[-s.I*s.sin(x),s.cos(x)]])
U=s.diag(s.exp(s.I*y),s.exp(-s.I*y))*C
assert s.trigsimp(U.det())==1 and s.simplify(s.expand_complex(U.trace())-2*s.cos(x)*s.cos(y))==0
D=s.acos(s.cos(x)*s.cos(y));assert s.simplify(s.diff(D,y,2).subs(y,0).subs(s.sqrt(1-s.cos(x)**2),s.sin(x))-s.cot(x))==0
corr=-x*x*y*y/(6*z)
assert s.simplify(s.series(s.cos(t*z+corr*t**3)-s.cos(x*t)*s.cos(y*t),t,0,6).removeO())==0
assert s.series(x*s.cot(x),x,0,6).removeO()==1-x**2/3-x**4/45
P,u,b=s.symbols('P u b',real=True);assert s.diff(s.exp(P)*(x+u*P),P).subs(P,0)==x+u
# Independent cross-check of boost with a complex derivative at one point
A,B,J,K,v,m,h=s.symbols('A B J K v m h',real=True,nonzero=True); psi=A+s.I*B;grad=J+s.I*K
kin=lambda g:h*h*s.expand_complex(g*g.conjugate())/(2*m)
assert s.simplify(kin(grad+s.I*m*v*psi/h)-kin(grad)-v*h*s.im(psi.conjugate()*grad)-m*v*v*(A*A+B*B)/2)==0
print('PASS trace determinant curvature continuum coefficient clock derivative boost; angle 0.5:',float((x*s.cot(x)).subs(x,s.Rational(1,2))),float((s.tan(x)-x).subs(x,s.Rational(1,2))))

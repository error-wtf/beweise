"""Radial Fourier angular average for the finite-speed field; exact checks."""
import sympy as s
b,u=s.symbols('b u',real=True)
x=b*b*u*u
assert s.cancel(1/(1-x)-1-x-x*x/(1-x))==0
assert s.simplify(s.diff(s.atanh(b*u)/b,u)-1/(1-x))==0
assert s.integrate(u*u,(u,0,1))==s.Rational(1,3)
assert s.series(s.atanh(b)/b,b,0,6).removeO()==1+b**2/3+b**4/5
T,V,c,m,N,v=s.symbols('T V c m N v',nonzero=True,real=True)
L=m*N*v**2/2-T-V*(1+v**2/(3*c*c))
assert s.simplify(s.diff(L,v,2).subs(V,-2*T)-(m*N+4*T/(3*c*c)))==0
print('PASS: angular resolvent, quadratic moment 1/3, positive field inertia +4T/(3c_Xi^2) under virial; fixed radial shape')

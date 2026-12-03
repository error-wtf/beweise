"""Neutral scalar-tensor branch, not the locked electric member. Exact local IVP and Maxwell reduction."""
import sympy as s
r,f,h=s.symbols('r f h',positive=True); phi,p=s.symbols('phi p',real=True); F=2-phi; b=-1
box=-b*h*p**2/(2*F+3*b*b)
u=(h*p**2/2-F*(h-1)/r**2-2*b*h*p/r)/(h*(F/r+b*p/2)) # logarithmic f derivative
hp=r/F*(-h*p**2/2+b*h*u*p/2-b*box)-(h-1)/r
pp=box/h-(2/r+u/2+hp/(2*h))*p
def dr(x):return s.diff(x,r)+sum(s.diff(x,k)*v for k,v in [(f,f*u),(h,hp),(phi,p),(p,pp)])
G0=(h-1)/r**2+hp/r;G1=(h-1)/r**2+h*u/r;G2=h*(dr(u)/2+u**2/4+u/(2*r))+hp*(u/4+1/(2*r))
res=[F*G0+h*p**2/2-b*h*u*p/2+b*box,F*G1-h*p**2/2-b*(h*pp+hp*p/2-box),F*G2+h*p**2/2-b*(h*p/r-box),box-b*(G0+G1+2*G2)/2]
assert all(s.factor(e)==0 for e in res)
y0={r:1,f:1,h:1,phi:1,p:-s.Rational(1,3)};print('exact IVP at r=1:',[v.subs(y0) for v in (f*u,hp,p,pp)])
assert all(e.subs(y0)!=0 for e in (F,r,f,h,2*F+3,F/r+b*p/2,p))
L=s.symbols('L',positive=True);W=s.sqrt(f*h);v1=r**2*s.sqrt(h/f)/2;v9=1/(2*W);v10=-W/2
# Z=v1 V; dr=W dr_star; Z_r=Z_star/W; rescale the action by L/2
assert [s.simplify(c) for c in (-W/(2*v10), -1/(2*W*v9), -L*W/(2*v1))]==[1,-1,-L*f/r**2]
assert s.simplify(-L*W/(2*v1)+L*h/r**2)!=0 # distinguishes f vs h, even when f=h at initial point
print('PASS four field residuals identically zero, regular local neutral branch; exact Z-action coefficients 1, -1, -L*f/r^2')

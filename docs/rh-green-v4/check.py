"""Reproduce the two independent finite certificates, no zeta library routine."""
import json,sys,math
from pathlib import Path
import sympy as sp
from flint import arb as R,acb as C,ctx
assert __debug__
x,y=sp.symbols('x y')
f=10*x*(1-x)**2
H=sp.expand((1+f/4)*(27*x-4)+sp.diff(f,x)-11*f*f/4)
assert sp.expand(2*H+550*x**6-2200*x**5+3165*x**4-1910*x**3+315*x*x+46*x-12)==0
B=[]
for j in range(8):
 p=sp.Poly(H.subs(x,(j+y)/8),y)
 b=[sum(p.nth(i)*math.comb(k,i)/math.comb(6,i) for i in range(k+1)) for k in range(7)]
 assert min(b)>0
 assert sp.expand(sum(b[k]*math.comb(6,k)*y**k*(1-y)**(6-k) for k in range(7))-p.as_expr())==0
 B.append(list(map(str,b)))
assert sp.Poly(H,x).count_roots(0,1)==0
ctx.prec=192
assert R.pi()*20+R(1)/1000<63
assert (-R(100)).exp()>R(1)/10**44
assert (20*R.pi()+R(1)/1024)**2<4000
assert (R.pi()/10).sqrt()*(R(49)/160).exp()<1
assert R(1).cosh()<2
N=256
bounds=[]
for j in range(100):
 s=C(R(R(201+2*j)/400,(R(1)/400).upper()),20*R.pi()+R(0,(R(1)/1000).upper()))
 assert s.real.contains(R(100+j)/200) and s.real.contains(R(101+j)/200)
 assert s.imag.contains(20*R.pi()+R(1)/1000) and s.imag.contains(20*R.pi()-R(1)/1000)
 Z=sum((-s*R(n).log()).exp() for n in range(1,N+1))+(-s*R(N).log()).exp()*(N/(s-1)-R(1)/2)
 assert Z.real>R(25)/12,(j,Z)
 bounds.append(str(Z.real))
out=dict(bernstein=B,N=N,precision=ctx.prec,real_part_boxes=bounds)
Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+'\n')
print('56 rational coefficients positive, 100 boxes Re Z256 > 25/12, 0 polynomial roots')

from spur import A,C,I,ctx,pi,traces,h,P
from fractions import Fraction as Q
from pathlib import Path
import flint
B=A(1)/4
def ar(x):return A(x.numerator)/x.denominator
# IVT certificate: exact dyadic coordinates, strict inclusion tests (no fit or tolerance-based root).
lo,hi=Q(-24),Q(-20)
assert traces(ar(lo),B)[0]>0 and traces(ar(hi),B)[0]<0
for _ in range(15):
    m=(lo+hi)/2; v=traces(ar(m),B)[0]
    if v>0:lo=m
    elif v<0:hi=m
    else:raise ValueError('unresolved sign')
box=A(ar((lo+hi)/2),ar((hi-lo)/2));s=C(A(1)/4,box); X=s*(s-1)*(-s*pi.log()/2).exp()*(s/2).gamma()*s.zeta()/4
assert X.is_finite() and abs(X)>0
print('flint',flint.__version__,'bits',ctx.prec,'eta endpoints',lo,hi,'xi/2 on WHOLE segment',X,'|xi/2|',abs(X))
# Independent from incomplete gamma: Arb integration of entire finite-mode integrand.
# n>5 all x: same absolute series majorant, here starting with n=6.
# x>=2, n<=5: e^(2x)>=e^4(1+2(x-2)); integrate exponentials analytically.
def quad(s):
    ks=[pi*n*n for n in range(1,6)];E=A(4).exp();e=3*36*pi*(-36*pi).exp()/(1-(A(7)/6)**2*(-13*pi).exp());
    for k in ks:e+=(2*k*k+3*k)*A(10).exp()*(-k*E).exp()/(2*k*E-5)
    def fun(x,analytic):
        y=(2*x).exp(); a=(x*(A(9)/2+s)).exp();b=(x*(A(5)/2+s)).exp();return sum((2*k*k*a-3*k*b)*(-k*y).exp() for k in ks)
    val=sum(C.integral(fun,A(j)/4,A(j+1)/4,abs_tol=A(2)**-92,rel_tol=A(2)**-92) for j in range(8));err=A(0,e.upper());return val+C(err,err)
for t,sign in [(lo,1),(hi,-1)]:
    eta=ar(t); a=C(eta,B);u=quad(-I*a);v=-quad(I*a)
    # Algebraically different expression, after polarizing M(v)-M(u); v-u=-jump.
    fu=-I*h-a*u;fv=-I*h-a*v; D=((u-v)*(u+v).conjugate()).real+((fv-fu)*(fv+fu).conjugate()).real/P
    ref,j=traces(eta,B);assert D.is_finite() and sign*D>0 and D.overlaps(ref) and (u-v).overlaps(j);print(t,'gamma',ref,'quad',D,flush=True)
print('STRICT_SEAM_SEPARATION_COUNTEREXAMPLE; equality exists by continuity; Xi != 0 on witness segment.')

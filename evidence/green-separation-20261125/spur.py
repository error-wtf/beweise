"""Seam test on the actual even Gaussian Xi kernel; not a Schur grid or an RH test."""
import sys
from pathlib import Path
from flint import arb as A, acb as C, ctx
ctx.prec=192
sys.path.insert(0,str(Path(__file__).parent/'pin'))
from src.certification.theta_interval import profile_derivative_balls
p,P,_,_,h=profile_derivative_balls(A(0),30,192)
assert P>0 and h>0 and p.contains(0)  # p(0)=0 by evenness, not inferred from interval inclusion
pi=A.pi(); I=C(0,1)

def half(s):
    # integral_0^infty exp(s*x)*theta(x) dx, |Re(s)| <= 1/2
    assert abs(s.real)<=A(1)/2
    def mode(k,a):
        v=(a+s)/2
        return C(k).gamma_upper(v)*(-v*k.log()).exp()/2
    acc=C(0)
    for n in range(1,9):
        k=pi*n*n; acc+=2*k*k*mode(k,A(9)/2)-3*k*mode(k,A(5)/2)
    # n>=9: |term| integral <= (2*k^2+3*k)*exp(-k)/(2*k-5) <= 3*k*exp(-k).
    # Consecutive majorants have decreasing ratio ((n+1)/n)^2 exp(-pi*(2*n+1)).
    k=pi*81; ratio=(A(10)/9)**2*(-19*pi).exp();assert ratio<1 and k>5
    e=(3*k*(-k).exp()/(1-ratio)).upper();err=A(0,e)
    return acc+C(err,err)

def traces(eta,beta):
    a=C(eta,beta); um=half(-I*a); up=-half(I*a); jump=um-up
    # At x=0, momentum is -i(theta-i*alpha*u); reflection flips momentum sign only.
    def M(u):return -abs(u)**2+abs(-I*h-a*u)**2/P # divided by common positive q(0)
    # Independent normalization check against xi(s)/2 for this literal source.
    s=C(A(1)/2)+I*a; xi=s*(s-1)*(-s*pi.log()/2).exp()*(s/2).gamma()*s.zeta()/4
    assert jump.overlaps(xi) and jump.is_finite() and xi.is_finite()
    return M(up)-M(um),jump

if __name__=='__main__':
    for n in (1,4,8,12,14,16,20,24):
        val,j=traces(-n,A(1)/4);print(-n,val.str(12),j.str(9),flush=True)

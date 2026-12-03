"""Separate segment check with only Volterra integrals, no zeta evaluator in bounds."""
from spur import A,C,I,pi,half,h,P,traces
B=A(1)/4; lo=-A(2563)/128; hi=-A(164031)/8192; mid=(lo+hi)/2; rad=(hi-lo)/2
# Bound |d_eta| for both half transforms combined. theta>0 for x>=0 as 2*pi*n²*exp(2x)>3.
# On 0<=x<=1 drop x. On x>=1 majorize the two weights times theta by
# 4*pi²*n^4 exp(5*x - pi*n² exp(2*x)). With x=1+u use exp(2u)>=1+2u.
E=A(2).exp();a=2*pi*E-5;rho=16*(-3*pi*E).exp();assert a>0 and rho<1
T=4*pi**2*(5-pi*E).exp()*(1/a+1/a**2)/(1-rho)
L=(half(C(B))+half(C(-B))).real.upper()+T.upper();assert L < A(27)/100
alpha=C(mid,B);um=half(-I*alpha);up=-half(I*alpha);jump=um-up;lower=(abs(jump)-rad*L).lower();assert lower>0
# Enclose both traces on the full segment, giving each the safe combined Lipschitz allowance.
e=A(0,(rad*L).upper());u=um+C(e,e);v=up+C(e,e); abox=C(A(mid,rad),B)
energy=lambda w:abs(w)**2-abs(-I*h-abox*w)**2/P
el,er=energy(u),energy(v);assert el>0 and er>0
print('uniform first-moment bound',L,'; min |u_minus-u_plus| >=',lower,'; E_L/q0',el,' E_R/q0',er)

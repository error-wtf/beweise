# V32: Wurmlochhals im Vakuumsektor von M1 (Einheiten G=c=1, G*M=1 im Fernfeld)
# q = rho*y'(rho) (Kehle <=> q = 1), a = l*exp(y)/rho, u = -ln(rho) (Integration nach innen)
#   dq/du = q*(1 + a^2 q^2 (3q-2)) / (1 + 6 a^2 q^2),   d(ln a)/du = 1 - q
# Fuer q > 2/3 ist dq/du > 0. L* = l/(G*M) des Grenzzustands (Fluss -> 0 im Ursprung).
import numpy as np
from scipy.integrate import solve_ivp
# u=-ln r, state (q, ln a): autonomous form of the vacuum equation
def rhs(u,s):
    q,la=s; a2=np.exp(2*min(la,300))
    return [q*(1+a2*q*q*(3*q-2))/(1+6*a2*q*q), 1-q]
def run(L):
    r0=1e3*L; q0=1/r0; y0=-1/r0
    esc=lambda u,s: s[0]-2/3; esc.terminal=True
    die=lambda u,s: s[0]-0.05 if u>0 else 1; die.terminal=True
    return solve_ivp(rhs,(-np.log(r0),60),[q0,np.log(L*np.exp(y0)/r0)],events=[esc,die],rtol=1e-12,atol=1e-14,method="Radau")
a,b=2.0,4.0
for i in range(45):
    m=(a+b)/2
    if len(run(m).t_events[0]): a=m
    else: b=m
s=run(b)
print("L*=%.6f  K=%.6f  max q on limit side=%.4f"%(b,1/b,s.y[0].max()))

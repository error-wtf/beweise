"""V34/V35 critical vacuum branch. Run with Python 3 and SciPy.
x=log b. Integrate outward with y shifted by a constant and log q.
At infinity impose y=0 and rho*q/mu -> 1, hence L*=lim b/q².
The inner asymptotic and the choice of branch are assumptions.
"""
from math import exp, log, sqrt
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def field(q,b):
    return (1+b*b*(3*q-2))/(1+6*b*b)

def stability(q,b):
    return 2*(1-q)*(1-2*q)-field(q,b)

def integrate(method,rtol,step,start,end):
    def rhs(x,z):
        q=exp(z[0])
        f=field(q,exp(x))
        return f/(1-q+f), -q/(1-q+f)
    sol=solve_ivp(rhs,(log(start),log(end)),(log(2/3-1/(9*start**2)),0.),
                  method=method,rtol=rtol,atol=rtol/100,max_step=step,dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)
    def q(x):
        return exp(sol.sol(x)[0])
    xf=log(end)
    # From dy/dq=-1/F and F=1+O(b²), y_far=-q_far+O(q_far*b_far²).
    yinf=sol.sol(xf)[1]+q(xf)
    L=exp(xf-2*sol.sol(xf)[0]+q(xf))
    xp=brentq(lambda x:q(x)-0.5,xf,0.,xtol=1e-14)
    xi=brentq(lambda x:stability(q(x),exp(x)),xf,xp,xtol=1e-14)
    bp=exp(xp)
    D=exp(sol.sol(xp)[1]-yinf)
    R=L*0.5/bp
    impact=R/D
    qi=q(xi)
    Ri=L*qi/exp(xi)
    ratio=sqrt(field(0.5,bp))
    # Independent curvature check via log C=4y-2log rho in x.
    def coords(x):
        y=sol.sol(x)[1]-yinf
        lr=log(L)+y+log(q(x))-x
        return lr,4*y-2*lr
    h=0.0005
    l0,c0=coords(xp)
    lm,cm=coords(xp-h)
    lp,cp=coords(xp+h)
    curvature=4*(cm-2*c0+cp)/(lp-lm)**2
    assert curvature<0 and abs(sqrt(-curvature/2)-ratio)<1e-5
    assert abs(exp(2*xi)*(14-39*qi+24*qi**2)-(-1+6*qi-4*qi**2))<1e-11
    assert stability(q(xi-0.01),exp(xi-0.01))>0>stability(q(xi+0.01),exp(xi+0.01))
    assert abs(exp(l0)-R*D)<1e-10
    return dict(L_star=L,mu_over_ell=1/L,b_ph=bp,D_ph=D,rho_ph=R*D,R_ph=R,
                impact=impact,q_ISCO=qi,R_ISCO=Ri,Lambda_Omega=ratio,
                Omega=1/impact,Lambda=ratio/impact)

def main():
    settings=[('RK45',1e-9,0.08,30,1e-12),('DOP853',1e-11,0.04,100,1e-16),
              ('DOP853',1e-13,0.02,300,1e-20)]
    for i,setting in enumerate(settings):
        print('run',i+1,'method, rtol, max_step, b_in, b_out',*setting)
    rows=[integrate(*s) for s in settings]
    print('radii in mu, rates in c/mu')
    print(f"{'quantity':<14}{'run 1':>16}{'run 2':>16}{'run 3':>16}{'|2-3|':>13}")
    for k in rows[0]:
        a,b,c=(r[k] for r in rows)
        print(f'{k:<14}{a:16.10f}{b:16.10f}{c:16.10f}{abs(b-c):13.3e}')
    assert max(abs(rows[1][k]-rows[2][k]) for k in rows[0])<1e-7
    # Deliberately wrong alternatives: identify a timelike ISCO with the photon ring,
    # use the supercritical b=2, or omit the lapse in the impact parameter.
    r=rows[-1]
    assert stability(0.5,r['b_ph'])<0 and field(0.5,2)<0
    assert abs(r['R_ph']*r['Omega']-1)>0.1
    print('Convergence and negative controls passed. Numerical evidence only.')

if __name__=='__main__':
    main()

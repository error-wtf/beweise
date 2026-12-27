"""Directed interval evaluation of the SSZ portal's quintic Hermite bridge."""
from flint import arb, arb_poly, ctx
from fractions import Fraction as Q
ctx.prec=192
def need(test):
    if not test: raise ArithmeticError("V27 gate")
def a(q): return arb(q.numerator)/q.denominator
def sign(x): return 1 if x>0 else -1 if x<0 else 0
P=(1+arb(5).sqrt())/2
l=arb(9)/5
r=arb(11)/5
w=r-l
e=(-P/l).exp()
c=2-e
d=-w*P*e/l**2
f=w*w*e*(2*P/l**3-P**2/l**4)/2
A=1+1/(2*r)-c-d-f
B=-w/(2*r**2)-d-2*f
C=w*w/r**3-2*f
F=arb_poly([c,d,f,10*A-4*B+C/2,-15*A+7*B-C,6*A-3*B+C/2])
x=arb_poly([l,w])
p=F.derivative()*(1/w)
q=p.derivative()*(1/w)
D=F+x*p
S=(3*p+x*q)*F+x*p*p
def isolate(poly):
    roots=[]
    def visit(lo,hi,n):
        need(n<60)
        mid=(lo+hi)/2
        box=a(mid)+arb(0,a((hi-lo)/2))
        if sign(poly(box)):return
        if sign(poly.derivative()(box)):
            sl,sh=sign(poly(a(lo))),sign(poly(a(hi)))
            need(sl*sh!=0)
            if sl==sh:return
            if n>=36:
                roots.append((lo,hi,sl,sh))
                return
        visit(lo,mid,n+1)
        visit(mid,hi,n+1)
    visit(Q(0),Q(1),0)
    return roots
def report():
    need(not isolate(F) and F(0)>0 and not isolate(p) and p(0)<0)
    for name,poly in [('light',D),('stability',S)]:
        roots=isolate(poly)
        print(name,len(roots))
        for lo,hi,sl,sh in roots:
            box=a((lo+hi)/2)+arb(0,a((hi-lo)/2))
            print(x(box),sl,sh,'sign D',sign(D(box)))
if __name__=='__main__':report()

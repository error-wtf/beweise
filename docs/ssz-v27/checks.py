"""Fixed controls, no fitted coefficients. python-flint 0.9.0."""
from bridge import F,p,q,D,S,isolate,need,sign,a,Q,report
from fractions import Fraction
from itertools import product
def controls():
    report()
    def positions(poly):
        return [(int(10**8*(Q(9,5)+Q(2,5)*lo)),int(10**8*(Q(9,5)+Q(2,5)*hi)),sl,sh)
                for lo,hi,sl,sh in isolate(poly)]
    # Only topology and domain are assertions. Coordinates are output.
    def check(light,stability,accept_negative):
        ls=isolate(light)
        ss=isolate(stability)
        need(len(ls)==len(ss)==2)
        need([(l,r) for _,_,l,r in ls]==[(1,-1),(-1,1)])
        need([(l,r) for _,_,l,r in ss]==[(-1,1),(1,-1)])
        need(ls[0][1]<ss[0][0]<ss[0][1]<ls[1][0]<ls[1][1]<ss[1][0])
        need(sum(accept_negative or sign(light(a((lo+hi)/2)))==1 for lo,hi,_,_ in ss)==1)
    check(D,S,False)
    def frame(weight):
        rows=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
        for i,j in product(range(3),repeat=2):
            val=sum((u[i]-v[i])*(u[j]-v[j]) for k,u in enumerate(rows) for v in rows[k+1:])
            need(weight*val==int(i==j))
    frame(Fraction(1,16))
    def ppn(k,beta):need(Fraction(5,2)-k==beta)
    ppn(0,Fraction(5,2))
    for label,trial in [('light sign',lambda:check(-D,S,False)),
       ('spacelike orbit',lambda:check(D,S,True)),
       ('normalization',lambda:frame(Fraction(1,4))),
       ('linear GR match',lambda:ppn(0,1))]:
        try:trial()
        except ArithmeticError:print('rejected',label)
        else:raise ValueError(label)
if __name__=='__main__':controls()

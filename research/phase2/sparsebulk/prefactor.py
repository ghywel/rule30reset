"""Sharp integral prefactor for a gate cover via integer enumeration + subinvariance."""
from pathlib import Path
from rate import image,rate
import sys

def bound(path,P):
    G=[tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()]
    # Find a positive supersolution w for lambda=P/1000, scale immaterial.
    v=rate(path)
    assert min(v)>0 and all(1000*x<=P*y for x,y in zip(image(G,v),v))
    # f_m=A^m 1. Once f_m is covered by a multiple of w, all later m
    # are covered by the same constant on the initial state.
    u=[1]*len(v)
    C=1
    peak=0
    p=q=1
    for m in range(20001):
        if u[0]*q>C*p:
            C=(u[0]*q+p-1)//p
            peak=m
        if m%25==0 and all(a*v[0]*q<=b*C*p for a,b in zip(u,v)):
            print('P',P,'Q 1000','sharp integer C',C,'lower witness m',peak,'certificate m',m,flush=True)
            return
        u=image(G,u)
        p*=P
        q*=1000
    raise ValueError('no domination within range')
if __name__=='__main__':bound(sys.argv[1],int(sys.argv[2]))

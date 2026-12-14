"""Seek a short integer potential for the two complementary phases."""
import numpy as np
from frequency import right,readout,valid


def mask(h,l,w):
    # Low h bits of the child word determine right eligibility.
    # High l+1 determine the l future source readings by differencing.
    past=np.array([right(x,h,w) for x in range(1<<h)],dtype='int16')
    past+=past[::-1].copy()
    west=np.array([valid(readout(x,l),False) for x in range(1<<l)])
    i=np.arange(2<<l)
    west=west[(i^(i>>1))%len(west)]
    return (west[:,None]*past.reshape(2,-1)[(i&1),:]).ravel()


def solve(g,p,q):
    n=len(g)//2
    v=np.zeros(n,dtype='int16')
    score=g*q-p
    for it in range(1,241):
        b=score+np.repeat(v,2)
        a=np.maximum(b[:n],b[n:])
        if (a<=v).all():
            assert np.all(score+np.repeat(v,2)<=np.tile(v,2))
            return it,int(v.max())
        v=np.maximum(v,a)
    return None


def run():
    for h,w in ((9,18),(10,20)):
        for l in range(11,15):
            g=mask(h,l,w)
            for p,q in ((2,5),(4,9),(5,11),(6,13),(7,15),(8,17),(9,19),(1,2),(8,15),(4,7)):
                if (ans:=solve(g,p,q)):
                    print(h,l,w,p,q,ans,flush=True)
                    break
            else:
                print(h,l,w,"inconclusive",flush=True)
            if p*2<=q:
                break


if __name__=='__main__':
    run()

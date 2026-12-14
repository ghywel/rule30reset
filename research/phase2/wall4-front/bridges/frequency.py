"""Bound missed ticks around a permanent white by a finite time graph. Needs numpy."""
from functools import cache
from itertools import product
import numpy as np
from backwards import valid, readout


@cache
def children(a,b,h):
    rows=[]
    for initial in (0,1):
        c=initial
        for j in range(h-1):
            c |= (((a ^ (b|c)) >> j)&1) << (j+1)
        rows.append(c)
    return tuple(rows)


def right(z,h,w):
    """z records the first child, low bit first. Keep an unfinished black run mod 3."""
    worlds={(z,(1<<h)-1,1+(z>>(h-1)))}
    for j in range(3,w+1):
        fresh=set()
        for a,b,r in worlds:
            for c in children(a,b,h):
                if (c>>(h-1)):
                    fresh.add((b,c,(r+1)%3))
                elif r!=1:
                    fresh.add((b,c,0))
        worlds=fresh
        if not worlds:
            return False
    return True


def weights(h,l,w):
    # h child bits through the present and l more into the future.
    past=np.array([right(x,h,w) for x in range(1<<h)])
    future=np.array([valid(readout(x,l),False) for x in range(1<<l)])
    a=np.arange(1<<(h+l))
    return (past[a%len(past)] & future[(a^(a>>1))>>(h-1) & (len(future)-1)]).astype('int16')


def assess(g,p,q):
    # Exceeding p/q on a directed cycle forbids a potential.
    n=len(g)//2
    vals=np.zeros(n,dtype='int16')
    score=g*q-p
    for length in range(1,161):
        nxt=(score+np.repeat(vals,2)).reshape(2,n).max(axis=0)
        if np.all(nxt<=vals):
            assert np.all(score+np.repeat(vals,2)<=np.tile(vals,2))
            return ('bound',p,q,length,int(vals.max()))
        vals=np.maximum(vals,nxt)
    return None


def cycles(g,through=12):
    n=len(g)
    best=(0,1,'')
    for k in range(1,through+1):
        for y in range(1<<k):
            w=y
            while w<n*n and y:
                w=w*(1<<k)+y
            count=sum(int(g[(w>>j)%n]) for j in range(k))
            if count*best[1]>best[0]*k:
                best=(count,k,format(y,'0%db'%k)[::-1])
    return best


def run():
    for h,l,w in [(3,3,5),(5,5,7),(6,7,10),(7,8,12),(8,9,16),
                  (9,10,18),(10,11,20),(11,11,22)]:
        g=weights(h,l,w)
        lower=cycles(g)
        answer=None
        for p,q in ((2,5),(5,12),(3,7),(4,9),(5,11),(6,13),(7,15),(8,17),(1,2),(3,5),(2,3)):
            if lower[0]*q<=lower[1]*p and (answer:=assess(g,p,q)):
                break
        print('past future width',h,l,w,'permitted edges',g.sum(),'cycle',lower,answer,flush=True)


if __name__=='__main__':
    run()

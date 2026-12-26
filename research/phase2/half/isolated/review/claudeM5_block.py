# Independent test. Literal rows only: the initial row is a dict of bits, evolved from tick 0.
import random, itertools, sys
from fractions import Fraction as F
def spins_from(y0bits,w):
    # literal: row at one tick, site a black, sites a+1..a+2w-2 given; follow cell (a+i) after i ticks
    row=[1]+list(y0bits); out=[]
    for i in range(w):
        out.append(1 if row[0] else -1)
        # next tick, sites one to the east: new[p]=row[p-1]^(row[p]|row[p+1])
        row=[row[p-1]^(row[p]|row[p+1]) for p in range(1,len(row)-1)]
    return out
for w in range(1,8):
    n=2*w-2
    # triangular family
    z=[0]*n; fam=[spins_from(z,w)]
    for j in range(1,w):
        y=z[:]; y[2*j-1]=1; fam.append(spins_from(y,w))
    assert fam[0]==[1]*w and all(fam[j][:j]==[1]*j and fam[j][j]==-1 for j in range(1,w)),(w,fam)
print('triangular family holds, w<=7')
# conditional law: fix a random past (bits at > -v+2w-2), enumerate the 2^D block strings, check the average of block totals
def evolve_col(init,lo,hi,T):
    # init list for sites lo..hi ; returns rows as (offset,list)
    rows=[(lo,init)]
    for _ in range(T):
        o,r=rows[-1]; rows.append((o+1,[r[p-1]^(r[p]|r[p+1]) for p in range(1,len(r)-1)]))
    return rows
def cell(rows,t,x): o,r=rows[t]; return r[x-o]
random.seed(5)
for w,a in((1,0),(2,-1),(3,-1),(3,-2),(4,-2)):
    D=2*w-1
    for trial in range(6):
        v0=max(1,-a)+random.randrange(4)           # block uses diagonals v0..v0+D-1
        # sites >= -(v0-1) are the past; sites far east needed: time up to v0+D-1+a+w-1 at site a+w-1
        Tm=v0+D-1+a+w-1; E=a+w-1+Tm+1
        past=[random.randrange(2) for _ in range(-(v0-1),E+1)]
        tot=[0]*w; hs={}
        for bits in itertools.product((0,1),repeat=D):  # bits[k] at site -(v0+k)
            init=list(reversed(bits))+past; lo=-(v0+D-1)
            # pad west so the needed light cone exists (cells there do not matter)
            init=[0]*(2*Tm+4)+init; rows=evolve_col(init,lo-(2*Tm+4),E,Tm)
            S=[sum(2*cell(rows,v+a+i,a+i)-1 for v in range(v0,v0+D)) for i in range(w)]
            for i in range(w): tot[i]+=S[i]
            h=tuple(2*cell(rows,v0+D-1+a+i,a+i)-1 for i in range(w)); hs.setdefault(bits[:-1],[]).append(h)
        assert tot==[0]*w
        assert all(tuple(-x for x in p[0])==p[1] for p in hs.values())
        # law of h normalised to first spin +1 equals the law of spins_from over uniform y
        A=sorted(p[0] if p[0][0]==1 else p[1] for p in hs.values()); B=sorted(tuple(spins_from(y,w)) for y in itertools.product((0,1),repeat=2*w-2))
        assert A==B
print('block averages vanish, last ray flips, and its law is the fair one, for random pasts')

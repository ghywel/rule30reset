"""Direct t-tick pins from overlapping west prefixes. Python 3 + NumPy.
Bit zero is west. A mask of triples has bit a+2b+4c set for each allowed abc.
"""
import numpy as np
from functools import cache
from itertools import product
from edge import graph, diagonal


@cache
def compile_pins(t, w):
    """For every w-bit prefix of a (2t+3)-bit cone, collect every output triple."""
    assert 1 <= w <= 2*t+1
    y=np.arange(1<<(2*t+3),dtype=np.uint32)
    for _ in range(t):
        y ^= (y >> 1) | (y >> 2)
    cols=(y & 7).astype(np.uint8).reshape(-1,1<<w)
    masks=np.bitwise_or.reduce(1<<cols,axis=0)
    # Use all-white completion on ties for the point predictor.
    n=(cols & 1).sum(axis=0)*2
    pred=np.where(n==len(cols),cols[0]&1,n>len(cols)).astype(np.uint8)
    return masks.tolist(),pred.tolist()


def by_diagonal(t,w):
    """Same table from just the physical diagonal classes. No cone evolution."""
    states,_=graph(t,diagonal)
    turn=[[None]*2 for d in states]
    index={s:i for i,s in enumerate(states)}
    for i,d in enumerate(states):
        for bit in (0,1):
            y=bit
            for v in d:
                y ^= v!=0
            turn[i][bit]=(index[diagonal(d,y)],y)
    out=[]
    for x in range(1<<w):
        mask=0
        for i in range(len(states)):
            word=0
            for j in reversed(range(w)):
                i,y=turn[i][(x>>j)&1]
                word=(word<<1)|y
            mask|=1<<(word&7)
        out.append(mask)
    return out


def project(m,j):
    v=sum(1<<x for x in range(8) if x>>j&1)
    return int(bool(m & (255^v))) + 2*bool(m & v)


# For each triple mask retain neighbouring triples that agree on their overlap.
WEST=[sum(1<<x for x in range(8) if (m | (m>>4)) & (1<<(x>>1))) for m in range(256)]
EAST=[sum(1<<x for x in range(8) if m & (3 << (2*(x&3)))) for m in range(256)]
P=[[project(m,j) for m in range(256)] for j in range(3)]


def solve(masks):
    """Two passes. Result per cell: 1 white, 2 black, 3 unresolved; [] impossible."""
    m=list(masks)
    for i in range(1,len(m)):
        m[i] &= EAST[m[i-1]]
    if not m[-1]:
        return []
    for i in range(len(m)-2,-1,-1):
        m[i] &= WEST[m[i+1]]
    return [P[0][x] for x in m]+[P[1][m[-1]],P[2][m[-1]]]


def test():
    for t in range(1,11):
        for w in (2*t-1,2*t):
            table,_=compile_pins(t,w)
            assert sum(P[0][m]==3 for m in table)==1<<t
        if t<=5:
            for w in range(3,2*t+2):
                assert by_diagonal(t,w)==compile_pins(t,w)[0]
    # All 65,536 pairs of arbitrary masks, plus 3-overlap distinct-word cases.
    for a,b in product(range(256),repeat=2):
        rows=[r for r in range(16) if a>>(r&7)&1 and b>>(r>>1)&1]
        exact=[sum(1<<v for v in {r>>j&1 for r in rows}) for j in range(4)] if rows else []
        assert solve([a,b])==exact
    print('Diagonal, suffix and overlap checks passed',flush=True)


def windows(row,n,w):
    return [(row>>j)&((1<<w)-1) for j in range(n)]


def benchmark(t,w):
    table,predict=compile_pins(t,w)
    pin=sum(P[0][m]!=3 for m in table)
    row=1
    total=alone=together=errors=fixed=bad=0
    example=False
    for age in range(320):
        if age>=64:
            # Only cells whose entire true cone lies inside the original seed row.
            n=2*age+1-2*t
            keys=windows(row,n,w)
            masks=[table[x] for x in keys[:-2]]
            forced=solve(masks)
            # Give the final two positions the same separate prefix tests.
            for j in (n-2,n-1):
                flag=P[0][table[keys[j]]]
                if flag!=3:
                    masks[-1] &= sum(1<<x for x in range(8) if 1<<((x>>(j-n+3))&1)==flag)
            forced=solve(masks)
            assert len(forced)==n
            guess=[predict[x] for x in keys]
            check=row
            for _ in range(t):
                check ^= (check>>1) | (check>>2)
            for j,x in enumerate(keys):
                truth=(check>>j)&1
                assert forced[j]&(1<<truth)
                scalar=P[0][table[x]]
                assert scalar&(1<<truth) and scalar&(1<<guess[j])
                total+=1
                alone+=scalar!=3
                together+=forced[j]!=3
                errors+=truth!=guess[j]
                fixed+=truth!=guess[j] and forced[j]!=3
                if j<n-2:
                    y=guess[j]|guess[j+1]<<1|guess[j+2]<<2
                    assert (table[x]>>((check>>j)&7))&1
                    if not table[x]>>y&1:
                        bad+=1
                        if not example and t==8 and w==11:
                            print('Rejected triple',age,'site',j+t-age,
                                  'prefix',format(x,'011b')[::-1],
                                  'mask',table[x],'proposal',guess[j:j+3],
                                  'truth',[(check>>k)&1 for k in range(j,j+3)])
                            example=True
        row=(row<<2)^((row<<1)|row)
    print(t,w,pin,len(table),total,alone,together,errors,fixed,bad,flush=True)


def small():
    """First strict gain using only consecutive complete masks, with free ends."""
    for t in range(2,6):
        for w in range(3,2*t+1):
            table,_=compile_pins(t,w)
            for width in range(w+3,w+9):
                for x in range(1<<width):
                    a=[table[j] for j in windows(x,width-w+1,w)]
                    s=solve(a)
                    for i in range(2,len(a)):
                        if s[i]!=3 and all(P[j][a[i-j]]==3 for j in range(3)):
                            print('relational witness',t,w,format(x,'0%db'%width)[::-1],
                                  a,i,s)
                            return


if __name__=='__main__':
    test()
    small()
    print('t w forced-in-table table-size n scalar joint errors repaired rejected-triples')
    for k in (2,4,6,8,10):
        for length in sorted({k+1,k+3,2*k-3,2*k-1}):
            if 3<=length<=2*k:
                benchmark(k,length)

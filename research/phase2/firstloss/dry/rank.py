"""Rank = maximum number of turns on a path ending at a state, capped at eight."""
from local import edge
import sys
def rank_table(w):
    m=1<<(w-2)
    def turn(i,b):return ((i&1)==b)
    # Invert the transition graph. Tags outside the paired recurrent class
    # are bounded by the max number of turns on any backwards path.
    f=[0]*(m*m)
    for n in range(100):
        g=f.copy()
        for i,x in enumerate(f):
            for b in range(2):
                j=edge(i,b,w)
                g[j]=max(g[j],min(15,x+turn(i,b)))
        if f==g:break
        f=g
    else: raise ValueError()
    def hit(i,b,v):
        return any('010' in format((4|a*2|(q<<3))%(1<<(v+1)),'0%db'%(v+1)) for q,a in ((i%m,b),(i//m,1-b)))
    for i,x in enumerate(f):
        for b in range(2):
            j=edge(i,b,w)
            assert f[j]>=x and (x==15 or not turn(i,b) or f[j]>x)
            if x==15:
                for c in range(2):
                    if not hit(i,b,7):assert hit(j,c,7)
                    if not hit(i,b,8):
                        assert hit(j,c,8)
                        for d in range(2):assert hit(edge(j,c,w),d,8)
    # Pack states in row-major order with 4 low bits in each nibble
    print('histogram',[f.count(i) for i in range(16)],file=sys.stderr)
    cap=1+max(x for x in f if x<15)
    print('cap',cap,file=sys.stderr)
    assert cap==8
    print(hex(sum(min(x,cap)<<(4*i) for i,x in enumerate(f))))
if __name__=='__main__':rank_table(8)

"""Finite rooted example where distance four alone no longer selects."""
from itertools import product
from controls import counts

def tiny():
    # All 256 phase/suffix choices twice, by direct forward iteration.
    for b,c in [(0x17,0x1a),(0x2b,0x32)]:
        def at(x,t):return x>>(t%8)&1
        assert all(at(c,t+1)==at(c,t)^at(b,t) for t in range(8))
        low=0
        for t in range(8):
            for suffix in product((0,1),repeat=5):
                y=list(suffix)
                for j in range(t,t+32):
                    m=at(b,j)&(1-at(b,j+1))
                    n=at(b,j)^at(b,j+2)
                    a=[n,m]+y
                    y=[i^(q|r) for i,q,r in zip(a,a[1:],a[2:])]
                assert y[:4]==[at(b,t)^at(b,t+1),at(b,t),at(b,t),0]
                low+=y[4]==at(c,t)
        assert (low,256)==counts(8,b,4)
        print(hex(b),'light',hex(c),low,'of 256')

def edge(f,b):
    w=[0]*(f+1)
    w[f-1]=b
    for i in range(f-2,-1,-1):
        x=w[i+2]
        w[i]=(x>>1|((x&1)<<15))^(x|w[i+1])
    def step(x):return ((x<<2)^(x|(x<<1)))&((1<<(f+2))-1)
    ref=[int(''.join(str((a>>t)&1) for a in reversed(w)),2) for t in range(16)]
    mask=(1<<(f+1))-1
    assert all((step(r)&mask)==ref[(t+1)%16] for t,r in enumerate(ref))
    # Retain only six cells, feeding both exact settled bits from the west.
    for m in (3,4,5):
        varying=[]
        for t in range(16):
            ans={}
            left=f-m+1
            for v in range(1<<m):
                y=(v<<1)|(1-((w[left]>>t)&1))
                x=y
                for j in range(t,t+16*m):
                    d=((w[left-2]>>(j%16))&1)|(((w[left-1]>>(j%16))&1)<<1)
                    u=x*4+d
                    x=((u^(u>>1|u>>2)))&((1<<(m+1))-1)
                assert x&((1<<m)-1)==(ref[t]>>left)
                ans.setdefault(x>>m,y)
            if len(ans)>1:varying.append(t)
        print(f,'distance',m-1,'phases with both choices',varying)
        if m==4:assert not varying
    if f==53207:
        assert (w[f-4]>>5)&1==0
        # The two v are printed west to east, f-4 through f+1.
        for v,expected in [('100000',0),('100100',1)]:
            x=(ref[5]&((1<<(f-4))-1))|(int(v[::-1],2)<<(f-4))
            for _ in range(80):x=step(x)
            assert (x&mask)==ref[5] and (x>>(f+1))==expected
            print('phase 5',v,'eventual child bit',expected)
if __name__=='__main__':
    tiny()
    edge(53207,0x28c3)
    edge(58286,0x6f74)

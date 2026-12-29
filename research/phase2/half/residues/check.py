"""Scalar replay of the E13.4 identities, controls and examples. Bit 0 faces east."""
from itertools import combinations


def step(x):  # uncut, in the child's frame
    return x ^ ((x << 1) | (x << 2))


def at(x,j):
    return int(j >= 0 and (x >> j) & 1)


def support(x):
    return [i for i in range(x.bit_length()) if at(x,i)]


def moments(a, m=1, k=1):
    return tuple(sum(j**k for j in a if j % m == r) for r in range(m))


def diff(x,y):
    return [(i, at(y,i)-at(x,i)) for i in support(x^y)]


def signature(x, y):
    err = diff(step(x)>>1, y)
    res = [sum(s for j,s in err if j%3==r) for r in range(3)]
    return tuple((sum(res),sum(j*s for j,s in err),res[0]-res[2],res[1]-res[2]))


def controls():
    print('control, parent, claimed child, true child, errors (mass,dipole,r0-r2,r1-r2)')
    for name in ('90','150','hybrid'):
        x=3
        for t in range(3):
            y=(x>>1) ^ (x<<1)
            if name=='150':
                y ^= x
            if name=='hybrid':
                y ^= sum(1<<i for i in support(x) if i%2==0)
            print(name, x, y, step(x)>>1, signature(x,y))
            x=y
    for L in (1,2,4,8):
        x=(4**L-1)//3
        print('plant'+str(L),x,x,step(x)>>1,signature(x,x))


def identities():
    for x in range(1<<14):
        X=support(x)
        J=range(x.bit_length()+2)
        triples=[(at(x,j),at(x,j-1),at(x,j-2)) for j in J]
        U={j for j,abc in enumerate(triples) if abc==(0,0,0)}
        H={j for j,abc in enumerate(triples) if abc==(1,0,1)}
        S={j for j in X if j-1 not in X}
        E={j for j in X if j+1 not in X}
        V=support(step(x))
        Y=support(step(x)>>1)
        assert V==[j for j,(a,b,c) in enumerate(triples) if a^(b|c)]
        assert len(S)==len(E)
        assert len(Y)==3*len(S)-2*len(H)-at(x,0)
        assert sum(Y)==sum(S)+2*sum(E)-2*sum(H)+at(x,0)+2*len(H)
        for m in (2,3,6):
            for k in range(3):
                def v(T,r,h=0):
                    return sum((j+h)**k for j in T if (j+h)%m==r)
                for r in range(m):
                    assert v(V,r)==v(S,r)+v(E,r,1)+v(E,r,2)-2*v(H,r)
                    assert (v(V,r)+v(V,r,1)+sum(v(X,r,h) for h in range(3))
                            ==2*(v(J,r)-v(U,r))+v(J,r,1)-v(U,r,1)-v(H,r,1))
        # A primitive cube root kills 1+z+z². Compare coefficients modulo constants.
        adj=[sum((j%3==r) * (int(j in V)-int(j in S)+int(j in E)+2*int(j in H))
                 for j in J) for r in range(3)]
        assert len(set(adj))==1
    print('all 16384 finite parents of width <=14 verified')


def seed():
    x=1
    for t in range(256):
        v=step(x)
        for r in range(6):
            sites=[i+1 for i in support(x) if (i+1)%6==r]
            for a,b,c,d in combinations(sites,4):
                if a+d==b+c and at(v,a)==at(v,d)!=at(v,b)==at(v,c):
                    w=v^sum(1<<i for i in (a,b,c,d))
                    assert not ((w^v)&~(x<<1))
                    for k in (0,1):
                        assert moments(support(v),6,k)==moments(support(w),6,k)
                    print('seed t',t,'parent',bin(x),'true',bin(v),'claim',bin(w))
                    print('changes (index from new east, sign)',diff(v,w))
                    return
        x=v
    raise ValueError('no example in window')


if __name__=='__main__':
    identities()
    controls()
    seed()

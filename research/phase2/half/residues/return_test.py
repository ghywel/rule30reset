"""Seed cycles scan from the west. The separate return graph scans from the east."""
from itertools import combinations,product
from math import gcd


def from_west(x):
    return (x<<2) ^ (x|(x<<1))


def F(x):
    # From the EAST, as for the graph and census.
    return x ^ ((x<<1)|(x<<2))


def weights(u,v):
    return [(j,((v>>j)&1)-((u>>j)&1)) for j in range((u^v).bit_length()) if ((u^v)>>j)&1]


def isolated(x,y):
    s=y & (x<<1)
    return s & (s<<1)==0


def exchange(x):
    # True Y has neighbours 1 on both sides of each chosen site.
    pairs={}
    for j in range(3,x.bit_length()-1):
        w=(x>>(j-3))&31
        if w in (4,6):
            for k in range(j%6,j,6):
                if k>=3 and ((x>>(k-3))&31)==w:
                    key=(k+j,k%6)
                    if (key,10-w) in pairs:
                        return tuple(sorted((k,j)+pairs[key,10-w]))
                    pairs[key,w]=(k,j)


def test_seed(K=512):
    x=1
    seen={}; miss=[]; samples=[]
    mask=(1<<K)-1
    while x not in seen:
        t=len(seen)
        seen[x]=t
        e=exchange(x)
        if not e:
            miss.append(t)
        else:
            y=from_west(x)
            f=y^sum(1<<j for j in e)
            z=from_west(y)
            d=weights(y,f)
            assert len(set(j%6 for j in e))==1
            assert sum(a for j,a in d)==sum(j*a for j,a in d)==0
            assert weights(from_west(f),z)==[(j+2,a) for j,a in d]
            assert (y^f)&~(x<<1)==(from_west(f)^z)&~(f<<1)==0
            samples.append((t,e,d))
        x=from_west(x)&mask
        assert t<10000
    T=seen[x]
    print('width, preperiod, period, last failure',K,T,len(seen)-T,max(miss,default=-1))
    cyc=[s for s in samples if s[0]>=T]
    print('covered phases',len(cyc),'of',len(seen)-T)
    if cyc:
        print('example',cyc[0])
        print('last needed index in cycle',max(s[1][-1] for s in cyc))


def west(p):
    # Newest letter at bit 0. Rule inputs at bits 0,1,2.
    return p ^ ((p>>1)|(p>>2))


def transitions():
    # A position reads one input letter p and one proposed first child q.
    for a,b,x,y in product(range(32),range(4),range(2),range(2)):
        p,q=a*2+x,b*2+y
        h=west(p)
        z=west(h)
        d=y-(h&1)
        g=(z&1)-(west(q)&1)
        if d and not (p&2) or g and not (q&2):
            continue
        if (q&(p>>1))&3==3 or (z&(q>>1))&3==3:
            continue
        yield (a,b),(p&31,q&3),d,g


def reachable(edges,rev):
    s={(0,0)}
    while True:
        n=s|{e[1-rev] for e in edges if e[rev] in s}
        if n==s:
            return n
        s=n


def potential(es,V,c,d):
    # h(v) >= h(u) + c * first error + d * second error
    h=dict.fromkeys(V,0)
    for _ in range(len(V)):
        again=False
        for u,v,a,b in es:
            x=h[u]+c*a+d*b
            if x>h[v]:
                h[v]=x
                again=True
        if not again:
            return h


def analyse():
    es=list(transitions())
    V=reachable(es,0)&reachable(es,1)
    es=[e for e in es if e[0] in V and e[1] in V]
    print('return states, edges',len(V),len(es))
    found=[]
    for c,d in product(range(-6,7),repeat=2):
        if gcd(c,d)!=1:
            continue
        h=potential(es,V,c,d)
        if h is None:
            continue
        tight=[e for e in es if h[e[1]]==h[e[0]]+c*e[2]+d*e[3]]
        S=reachable(tight,0)&reachable(tight,1)
        bad=sum((a,b)!=(0,0) for u,v,a,b in tight if u in S and v in S)
        found.append((bad,abs(c)+abs(d),c,d,max(h.values())))
    print('separators (tight bad, norm, a, b, span)',sorted(found)[:5])
    # Independent direct census of possible edits through width 12.
    hits={}
    for x in range(1,1<<12,2):
        y=F(x); z=F(y)
        sub=x
        while sub:
            v=y^(sub<<1)
            sub=(sub-1)&x
            if not isolated(x,v) or not isolated(v,z) or ((z^F(v))&~(v<<1)):
                continue
            s=(v.bit_count()-y.bit_count(),z.bit_count()-F(v).bit_count())
            if s not in hits:
                hits[s]=(x,v)
    print('mass signatures',sorted(hits))
    for s in sorted(hits):
        if s[0]+s[1]==0 or s==(1,1):
            x,v=hits[s]
            print(s,bin(x),weights(F(x),v),weights(F(v),F(F(x))))


if __name__=='__main__':
    for K in (96,256,512):
        test_seed(K)
    analyse()
    # For large prefixes inspect the cycle only and verify the actual
    # choices by direct five-bit words. The two flanks shield the edits.
    K=4096
    x=1
    mask=(1<<K)-1
    seen={}
    while x not in seen:
        seen[x]=len(seen)
        x=from_west(x)&mask
        assert len(seen)<10000
    T=seen[x]
    print('cycle only',K,T,len(seen)-T)
    start=x
    for t in range(T,len(seen)):
        e=exchange(x)
        if e:
            y=from_west(x)
            f=y^sum(1<<j for j in e)
            z=from_west(y)
            d=weights(y,f)
            assert len(set(j%6 for j in e))==1
            assert sum(a for j,a in d)==sum(j*a for j,a in d)==0
            assert weights(from_west(f),z)==[(j+2,a) for j,a in d]
            assert (y^f)&~(x<<1)==(from_west(f)^z)&~(f<<1)==0
            assert not isolated(x,f)
        print(t,e)
        x=from_west(x)&mask
    assert x==start

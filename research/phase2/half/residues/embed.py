"""Find three-step splices in a certified prefix of the genuine western edge.
Slot j starts 011c10000 read WEST TO EAST. Each printed quartet consists of
two c=0 starts and two c=1 starts of equal sums, all congruent modulo 6.
"""
from itertools import combinations
from return_test import from_west as F, isolated


def phase(x,e):
    y=F(x)
    u=y^sum(1<<(i+5) for i in e)
    v=F(u)
    w=F(F(y))
    assert F(v)!=w and y!=u and F(F(y))==w
    for a,b in [(x,u),(u,v),(v,w)]:
        assert not ((F(a)^b)&~(a<<1)) and isolated(a,b)
    def diff(h):
        return sum((1 if ((x>>(i+3))&1) else -1) << (i+h) for i in e)
    assert u-y==diff(5) and w-F(v)==diff(7)-diff(9)
    assert F(v)^w==sum((1<<7|1<<9)<<i for i in e)
    for i in e:
        s=2*((x>>(i+3))&1)-1
        assert all(((b>>(i+h))&1)-((F(a)>>(i+h))&1)==d for a,b,h,d in
                   [(x,u,5,s),(v,w,7,s),(v,w,9,-s)])
    if len(e)==4:
        for a,b in [(x,u),(v,w)]:
            t=F(a)
            for r in range(6):
                mask=sum(1<<j for j in range(r,max(b.bit_length(),t.bit_length()),6))
                # Summing only differences avoids expanding the whole row.
                def terms(q):
                    while q:
                        bit=q&-q
                        yield bit.bit_length()-1
                        q-=bit
                pos=list(terms(mask&b&~t));neg=list(terms(mask&t&~b))
                assert len(pos)==len(neg) and sum(pos)==sum(neg)


def quartet(x,K):
    s=format(x,'0%db'%K)[::-1]
    pairs=[{},{}]
    positions=[[],[]]
    for i in range(K-8):
        if not (s.startswith('011',i) and s.startswith('10000',i+4)):
            continue
        c=int(s[i+3])
        for j in positions[c]:
            if (i-j)%6 or i-j<12:
                continue
            key=i%6,i+j
            for a,b in pairs[1-c].get(key,[]):
                e=sorted([a,b,i,j])
                if all(t-r>=12 for r,t in zip(e,e[1:])):
                    return e
            pairs[c].setdefault(key,[]).append((j,i))
        positions[c].append(i)


def run(K):
    x=1
    mask=(1<<K)-1
    for t in range(2*K):
        x=F(x)&mask
    start=x
    cert=[]
    for r in range(32):
        e=quartet(x,K)
        if e:
            phase(x,e)
        cert.append(e)
        x=F(x)&mask
    assert x==start
    print(K,'period 32 from',2*K,'hits',sum(bool(e) for e in cert))
    if all(cert):
        for r,e in enumerate(cert):
            print(r,*e)
        print('width needed',max(e[-1] for e in cert)+9)
        return True
    return False


if __name__=='__main__':
    # Independent exhaust over a five-bit halo on either side.
    for i in range(32):
        for j in range(32):
            for c in (0,1):
                phase(i|((22+8*c)<<5)|(j<<14),[5])
    print('both patterns, 2048 halo checks')
    for K in (8192,32768,65536,131072,262144):
        if run(K):
            break

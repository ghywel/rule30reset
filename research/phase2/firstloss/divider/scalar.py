"""Validate both independent sweeps and directly replay each extremum and miss.
Read two output paths, defaulting to the archived transcripts.
"""
import sys
from functools import lru_cache
from pathlib import Path

def bits(x,p):
    return [(x>>i)&1 for i in range(p)]

def derivative_word(q,p):
    word=[0]
    for v in bits(q,p):
        word.append(word[-1]^v)
    assert word[-1]==1
    return sum(v<<i for i,v in enumerate(word[:-1]))

@lru_cache(None)
def data(p,x,L):
    h=bits(x,p)
    b=h+[1-v for v in h]
    cols=[[0]*(2*p),b]
    while len(cols)<=L and any(cols[-1]):
        a,b=cols[-2:]
        # Find the periodic follower by trying both initial bits.
        choices=[]
        for v in [0,1]:
            c=[v]
            for r,s in zip(a,b):
                c.append(r^(s|c[-1]))
            if c[0]==c[-1]:choices.append(c[:-1])
        assert len(choices)==1
        cols.append(choices[0])
    return cols

def row_hits(cols,s):
    row=[c[s] for c in cols]
    out=set()
    i=0
    for j in range(1,len(row)):
        if row[j]==0:
            if (j-i-1)%3==1:out.add((i,j))
            i=j
    return out

def firsts(p,x,s,L):
    cols=data(p,x,L)
    a,b=[row_hits(cols,t) for t in (s,s+p)]
    def earliest(S):return min((j for i,j in S),default=0)
    def hits(u,v):
        same=u&v
        detected={(i,j) for i,j in same if cols[j-2][s-1]!=cols[j-2][s+p-1]}
        return [earliest(u|v),max(earliest(u),earliest(v)) if u and v else 0,
                earliest(same),earliest(detected)]
    def short(S):return {(i,j) for i,j in S if j-i==2}
    return hits(a,b)+hits(short(a),short(b))

def check(r1,r2):
    sources=drivers=failures=0
    for power in range(6):
        p=2**power
        c=r1[5*power:5*power+5]
        d=r2[9*power:9*power+9]
        assert c[0][:4]==d[0] and int(c[0][1])==p
        assert int(c[0][3])*p==int(c[0][5])==2**(p-1)
        for k,r in enumerate(c[1:]):
            m,q,s=int(r[2]),int(r[4],16),int(r[6])
            assert int(r[13])==0 and int(r[11])==int(d[k+1][7]) and m==int(d[k+1][1])
            if m:
                assert firsts(p,derivative_word(q,p),s,m)[k]==m
                sources+=1
            if int(r[11]):
                L,w,mask=int(r[16]),int(r[18],16),int(r[20],16)
                x=derivative_word(w,p)
                z=data(p,x,L)
                assert len(z)==L+1 and not any(z[-1])
                assert sum(1<<j for j in range(p) if not firsts(p,x,j,L)[k])==mask
                failures+=1
        for k,r in enumerate(d[1:]):
            m,x,s=int(r[1]),int(r[3],16),int(r[5])
            if m:
                assert firsts(p,x,s,m)[k]==m
                drivers+=1
    print('all four maxima and failure counts agree, each dyadic P through 32')
    print('record replays by source',sources,'by driver',drivers,'failing masks',failures)
    cols=data(4,0,88)
    for j in (2,6):
        print('P 4 q 8 phase',j,'resets',sorted(row_hits(cols,j)))
    assert not row_hits(cols,2)&row_hits(cols,6)
    print('full gap',len(cols)-1)
if __name__=='__main__':
    paths=sys.argv[1:] or ['census.txt','triples.txt']
    check(*[[s.split() for s in Path(f).read_text().splitlines()] for f in paths])

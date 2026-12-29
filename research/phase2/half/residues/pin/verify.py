"""Independent physical-site check of the strip game."""
from pathlib import Path
import sys


def pack(word):
    return sum(v<<i for i,v in enumerate(word))


def check(n,x,a,y):
    p=[a]+[(x>>i)&1 for i in range(n)]+[0]
    q=[(y>>i)&1 for i in range(n)]
    assert p[-2]==q[-1]==1
    assert not (a and p[1] and q[0])
    assert not any(p[i] and p[i+1] and q[i-1] and q[i] for i in range(1,n))
    e=[q[i]-(p[i]^(p[i+1]|p[i+2])) for i in range(n)]
    assert all(p[i+1] or not v for i,v in enumerate(e))
    assert sum(e)==sum(i*v for i,v in enumerate(e))==0


def main(f):
    with open(f) as data:
        n,N=map(int,next(data).split())
        moves={x:(u,v) for x,u,v in (map(int,line.split()) for line in data)}
    assert len(moves)==N
    for x,ys in moves.items():
        for a,y in enumerate(ys):
            assert y in moves
            check(n,x,a,y)
    print('checked',N,'states and',2*N,'transitions')
    found=set()
    row=[0]*1100+[1]+[0]*1100
    for t in range(1024):
        for c in (1100,1099):
            x=pack(row[c-n+1:c+1])
            if c not in found and x in moves and (c==1100 or row[1100:1102]==[0,1]):
                print('centre',int(c==1100),'tick',t,'state',x)
                found.add(c)
        if len(found)==2: return
        row=[0]+[a^(b|c) for a,b,c in zip(row,row[1:],row[2:])]+[0]


if __name__=='__main__':
    main(sys.argv[1])

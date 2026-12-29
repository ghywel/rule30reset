"""Find a common start and a finite warmup, given a nonempty winning set."""
from pathlib import Path
from functools import lru_cache
import sys, mmap, struct


def starts(n,k):
    west=set(int(l.split()[0]) for l in Path('strategy-1-1.txt').read_text().splitlines()[1:])
    row=1
    for t in range(2048):
        if t>=22+k:
            pin=(row>>(t-k-22))&((1<<22)-1)
            x=(row>>(t-k))&((1<<n)-1)
            if pin in west and x>>(n-1):
                yield t,pin,x
        row=(row<<2)^(row|(row<<1))


def options(n):
    def S(x):
        # Each black run contributes one true survivor except across the west seam.
        m=(1<<n)-1
        w=(x<<1)|1
        births=(w^(x>>1))&~x&m
        r=[j for j in range(n) if (x&~w)>>j&1]
        def rec(z,c,s,b):
            if c==0:
                if s==0:yield b|births
                return
            if not z or s<0 or c>z.bit_count():return
            a=z.bit_length()-1
            if s>=a:
                yield from rec(z&((1<<max(a-1,0))-1),c-1,s-a,b|(1<<a))
            yield from rec(z^(1<<a),c,s,b)
        yield from rec(x&((1<<(n-2))-2),len(r)-1,sum(r)-(n-1),1<<(n-1))
    # Cache the materialized alternatives.
    @lru_cache(maxsize=200000)
    def nxt(x):
        return tuple(S(x))
    return nxt


def ingress(n,k,d):
    with open(f'promises-{n}-{k}-{d}','rb') as f:
        data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    def value(x):return struct.unpack_from('=Q',data,8*(x-(1<<(n-1))))[0]
    nxt=options(n)
    for t,p,x in starts(n,k):
        front={x:()}
        for depth in range(17):
            union=0
            for a,history in front.items():
                union|=value(a)
                if union==(1<<64)-1:
                    print('seed tick, western state, eastern state, delay, reachable',t,p,x,depth,len(front))
                    with open('enter.txt','w') as f:
                        print(n,k,d,t,p,x,depth,file=f)
                        for b in range(64):
                            print(b,*next(h for a,h in front.items() if value(a)>>b&1),file=f)
                    return
            if len(front)>30000 or not front:break
            front={y:h+(y,) for x,h in front.items() for y in nxt(x) if value(y)}
    raise ValueError('no entrance found')


if __name__=='__main__':
    ingress(*map(int,sys.argv[1:]))

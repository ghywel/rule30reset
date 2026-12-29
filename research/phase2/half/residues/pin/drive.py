"""Produce a requested finite centre prefix, padded with zeros for the six-letter window.
The arbitrary infinite sequence theorem uses no padding. Run inside a generated table directory.
"""
import random
import sys
import mmap
from enter import options
from verify import check


def step(x):
    return (x<<2)^(x|(x<<1))


def launch():
    with open('strategy-1-1.txt') as data:
        next(data)
        west={x:(a,b) for x,a,b in (map(int,line.split()) for line in data)}
    with open('promises-26-12-1','rb') as f:
        bits=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    with open('enter.txt') as f:
        n,k,d,t,p,x,h=map(int,next(f).split())
        pre={a:xs for a,*xs in (map(int,line.split()) for line in f)}
    assert (n,k,d,t,h)==(26,12,1,39,3)
    return west,bits,pre,options(n)


def run(target,tables):
    west,bits,pre,choices=tables
    assert set(target)<=set('01') and target
    def window(j):
        return int((target[j:j+6]+'00000')[:6][::-1],2)
    row=1
    for _ in range(39):
        row=step(row)
    reported=[]
    changes=0
    for t in range(39,42+len(target)):
        left=t-34
        p=(row>>left)&((1<<22)-1)
        x=(row>>(left+22))&((1<<26)-1)
        incoming=(row>>(left-1))&1
        q=west[p][incoming]
        if t<42:
            y=pre[window(0)][t-39]
        else:
            w=window(t-42)
            future=window(t-41)
            y=next(z for z in choices(x) if (z>>12)&1==w&1 and
                   bits[(z-(1<<25))*8+future//8]&(1<<(future%8)))
        check(22,p,incoming,q)
        check(26,x,1,y)
        exact=step(row)
        shift=left+1
        claim=(exact&~(((1<<48)-1)<<shift))|((q|(y<<22))<<shift)
        e=exact^claim
        assert not e&~(row<<1)
        stay=claim&(row<<1)
        assert not stay&(stay>>1)
        assert claim.bit_length()==2*t+3 and claim&1
        assert exact.bit_count()==claim.bit_count()
        assert sum(j*(((claim>>(j+shift))&1)-((exact>>(j+shift))&1)) for j in range(48))==0
        changes+=e.bit_count()
        row=claim
        if t>=42:
            reported.append(str((row>>(t+1))&1))
    assert ''.join(reported)==target
    print(len(target),'requested bits, matched',target[:32],'illegal updates',changes)


if __name__=='__main__':
    tables=launch()
    if len(sys.argv)>1:
        run(sys.argv[1],tables)
    else:
        rng=random.Random(510)
        for target in ['0'*1024,'1'*1024,'01'*512,'001'*342,
                       ''.join(str(rng.randrange(2)) for _ in range(2048))]:
            run(target,tables)

"""Probe the two-bit law at the seed and with independent exterior bits."""
import random
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from predict import forecast


def trace(row,j,n):
    # Rule number, in coordinate order, in a shrinking cone.
    out=[]
    for t in range(n+1):
        out.append(''.join(map(str,row[j-1:j+2])))
        if t<n:
            row=[(30 >> (4*a+2*b+c))&1 for a,b,c in zip(row,row[1:],row[2:])]
            j-=1
    return out


def main(raw):
    samples={}
    with open(raw,'rb') as f:
        raw=f.read()
    for k in range(2):
        d,u=15*k+10,5*k+5
        length=d+u+2
        pattern='0'+'00111'*(4*k+3)+'0'
        mask=(1<<length)-1
        value=int(pattern[::-1],2)
        assert len(pattern)==length
        seen=Counter()
        for i in range(0,len(raw),8):
            x=int.from_bytes(raw[i:i+8],'little')
            cells=x>>(32-d-1)
            if cells&mask==value:
                left=(x>>(32-d-2))&1
                right=(x>>(32+u+1))&1
                seen[left,right]+=1
                if k==0:
                    row=[(x>>p)&1 for p in range(64)]
                    samples.setdefault((left,right),i//8)
                    z=forecast(row,31)
                    assert z.ticks==d+1 and z.columns=='W'*(1-left)+'C'+'E'*right
        print('Centre k',k,'observed switches and counts',sorted(seen.items()))
    print('Earliest',sorted(samples.items()))
    rng=random.Random(348)
    trials=0
    for k in range(12):
        d,u=15*k+10,5*k+5
        j=d+3
        rows=set()
        for a,b in product(range(2),repeat=2):
            for _ in range(3):
                row=[rng.randrange(2) for _ in range(2*j+1)]
                fixed=[a,0]+[0,0,1,1,1]*(4*k+3)+[0,b]
                row[j-d-2:j+u+2]=fixed
                z=forecast(row,j-1)
                col='W'*(not a)+'C'+'E'*b
                assert z.columns==col and z.ticks==d+1
                tr=trace(row,j,d+1)
                rows.add(tuple(tr[:-1]))
                assert tr[-2]=='000' and tr[-1]==str(a)+'0'+str(1-b)
                trials+=1
        assert len(rows)==1
    print('Artificial patches checked',trials)
    for d in range(1,121):
        u=(d+3)//3
        p=(2+3*d)%5
        j=d+3
        sample=[rng.randrange(2) for _ in range(2*j+1)]
        for i in range(-d,u+5):
            sample[j-1+i]=int((i+p)%5<3) ^ (i in (-d,u+4))
        paths=set()
        for west,east in product(range(2),repeat=2):
            r=sample.copy()
            r[j-d-2] = west ^ int(d%5 not in (1,3))
            r[j+1+u] ^= east
            y=forecast(r,j-1)
            assert y.ticks==d+1 and y.columns=='W'*west+'C'+'E'*east
            tr=trace(r,j,d+1)
            paths.add(tuple(tr[:-1]))
            assert tr[-2]=='000' and tr[-1]==str(1-west)+'0'+str(1-east)
        assert len(paths)==1
    print('Every wait from 2 to 121, four controls each, passed')
    s=148036
    x=int.from_bytes(raw[8*s:8*s+8],'little')
    base=[(x>>p)&1 for p in range(64)]
    print('Row',s,'sites -32 through +31',''.join(map(str,base)))
    for a,b in product(range(2),repeat=2):
        row=base.copy()
        row[20]=a
        row[38]=b
        tr=trace(row,32,11)
        # All four 12-row histories occur at the centre. The fourth
        # arises there with a different exterior. Locate the exact patch
        # separately by allowing a small translation of the observed sites.
        witness=samples.get((a,b),33406)
        x=int.from_bytes(raw[8*witness:8*witness+8],'little')
        assert trace([(x>>p)&1 for p in range(64)],32,11)==tr
        print('Bits',a,b,'trace',' '.join(tr),'also at centre',witness)
        if (a,b) not in samples:
            target=int("".join(map(str,row[20:39]))[::-1],2)
            for h in range(1,19):
                found=False
                for move in [-h,h]:
                    for i in range(0,len(raw),8):
                        x=int.from_bytes(raw[i:i+8],'little')
                        if ((x>>(20+move))&((1<<19)-1))==target:
                            print('Complete 19-site patch at site',move,'row',i//8)
                            assert trace([(x>>p)&1 for p in range(64)],32+move,11)==tr
                            found=True
                            break
                    if found: break
                if found: break


if __name__=='__main__':
    main(sys.argv[1])

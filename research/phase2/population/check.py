"""Independent small-word oracle, literal spacetime lives and the seed counts."""
from itertools import product
from sys import argv
import numpy as np


def tick(row):
    # Wolfram truth table, input and output in west-to-east order.
    a='00'+row+'00'
    return ''.join('00011110'[7-int(a[i:i+3],2)] for i in range(len(row)+2))


def stripe(x,j):
    # Extend through the implicit white exterior.
    assert x[j]=='1'
    m=1
    while (x[j-m] if j-m>=0 else '0')==str((m+1)%2):
        m+=1
    return m


def checkword(x):
    row=tick(x)
    parent='0'+x+'0'
    b=[i for i,(a,c) in enumerate(zip(parent,row)) if a+c=='01']
    d=sum(a+c=='10' for a,c in zip(parent,row))
    e=sum(a+c=='00' for a,c in zip(parent,row))
    l=sum(a+c=='11' for a,c in zip(parent,row))
    h=sum(parent.startswith('101',i) for i in range(len(x)))
    runs=parent.count('01')
    assert len(b)==2*(runs-h) and l==runs and d==x.count('1')-runs
    assert row.count('1')==3*runs-2*h and len(row)==len(b)+l+d+e
    # Read each newborn until its first actual white tick. Also check
    # cohort predictions that refer to an older survivor.
    lives={}
    u=row
    for m in range(1,len(row)+2):
        u=tick(u)
        for i in b:
            if i not in lives and u[i+m]=='0':
                lives[i]=m
        if len(lives)==len(b):break
    assert len(lives)==len(b)
    for i in b:
        assert stripe(row,i)==lives[i]
        if i>0 and parent[i-1]=='1':
            r=len(parent[:i])-len(parent[:i].rstrip('1'))
            pred=1 if r==1 else stripe(parent,i-2)+1 if r==2 else 2
        else:
            prev=parent.rfind('1',0,i)
            gap=i-prev
            pred=(2 if prev<0 or gap>=4 else 1 if gap==2 else lives[i-2]+2)
        assert lives[i]==pred,(parent,row,i,pred,lives)
        pair=i+2 in b and row[i+1]=='0'
        assert pair==(i>=1 and parent[i-1:i+4]=='10001')
        if pair:assert lives[i+2]==lives[i]+2
    return len(b)


def test(path, regions):
    k=sum(checkword(''.join(y)) for i in range(15) for y in product('01',repeat=i))
    print('32767 padded parents; newborn lifetimes checked by forward evolution',k)
    hist=np.fromfile(path,'<u4').reshape(-1,4).astype('i8')
    # Rebuild up to tick 32768 using one Python integer per row.
    # Only small examples and the first three western cuts need this oracle.
    a=1
    records=np.loadtxt(regions,dtype='i8')
    split={t:(v,p,l,u) for n,t,v,p,l,u in records if n<=32768}
    for t in range(1,32769):
        b=(a<<2)^((a<<1)|a)
        shift=a<<1
        if t<=256:
            raw=bin(a)[2:][::-1]
            assert bin(b)[2:][::-1]==tick(raw)
            if t<=48: checkword(raw)
        born=b&~shift
        wd=born&(a<<2)
        ed=born&a
        twin=wd&(ed>>2)&~(b>>1)
        hole=(a<<2)&a&~shift
        assert wd.bit_count()==ed.bit_count()
        assert tuple(hist[t-1])==(b.bit_count(),(b&shift).bit_count(),hole.bit_count(),twin.bit_count())
        if t in split:
            v,p,l,u=split[t]
            mask=(1<<int(v))-1
            assert (p,l,u)==((b&mask).bit_count(),(b&shift&mask).bit_count(),(shift>>int(v))&1)
        a=b
    print('32768 seed steps matched, with 256 literal rows and',len(split),'regional checks')
    # Direct count of the two types with survival at least m.
    for m in range(1,13):
        counts=[0,0]
        for word in product('01',repeat=m+2):
            if word[m]=='0' and word[m-1]!=word[m+1]:
                z=tick(''.join(word))
                if stripe(z,m+1)>=m:
                    counts[int(word[m-1])]+=1
        assert counts==[1,1]
    print('two types through age 12, one sufficient word per orientation at each threshold')


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    test(*argv[1:])

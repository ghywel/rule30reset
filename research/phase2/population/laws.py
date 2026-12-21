"""Small exact tests for the hand bounds, flip words and the fair reference."""
from fractions import Fraction as F
from itertools import product
from sys import argv
import numpy as np


def fair():
    # Three overlapping neighbourhoods under a uniform five-bit input.
    f=[]
    for x in product((0,1),repeat=5):
        u=[]
        for i in range(1,4):
            a,b,c=x[i-1:i+2]
            y=a^(b|c)
            u.append([y*(1-b),y*b,b*(1-y),(1-b)*(1-y),y-b,b,y])
        f.append(u)
    f=np.asarray(f,dtype=np.int64)
    g=4*f-f.sum(axis=0,keepdims=True)//8
    assert not np.any(g.sum(axis=0))
    rates=(g[:,0,:]*(g[:,0,:]+2*g[:,1,:]+2*g[:,2,:])).sum(axis=0)
    assert (rates==32*np.array([3,1,5,3,12,4,4])).all()
    print('fair B L D E net old new variance per site',*(F(int(a),512) for a in rates))


def doubling():
    # Right edge at bit zero. Search only the first 512 depths.
    selected=[]; m=1
    for j in range(1,513):
        r=1
        for _ in range(m):
            r=(r^((r<<1)|(r<<2)))&((1<<(j+1))-1)
        if r>>j:
            selected.append(j);m*=2
        if m==4096:break
    assert len(selected)==12
    print('first right depths at period 2 through 4096', *selected)
    r=1;seq=[];d=selected[-1]
    for t in range(2*m+32):
        y=(r^((r<<1)|(r<<2)))&((1<<(d+1))-1)
        flip=r^(y>>1)
        seq.append(sum(((flip>>(j-1))&1)<<k for k,j in enumerate(selected)))
        r=y
    for k in range(1,13):
        n=1<<k
        assert all((seq[i]&(n-1))==(seq[i%n]&(n-1)) for i in range(n,len(seq)))
        assert len({z&(n-1) for z in seq[:n]})==n
    print('physical flip words, every word once in a cycle, k=1..12')


def bounds(path):
    p,s,h,twin=np.fromfile(path,'<u4').reshape(-1,4).astype('i8').T
    prev=np.r_[1,p[:-1]]
    b=p-s
    d=prev-s
    e=2*np.arange(1,len(p)+1)+1-prev-b
    for m in range(1,5):
        a=1+((1<<(1<<m))+2)*(1<<m)
        if a>=len(b):break
        assert min(s[a:])>=m+1 and min(prev[a:])>=m+2 and (b[a:]+d[a:]).min()>=m+3
        for v,goal in ((b,2*m+4),(d,m+2),(e,m)):
            assert (v[a:-1]+v[a+1:]).min()>=goal
        print('all late dates through sample m=',m,'start',a)
    for x,scale in [(b,4),(d,4),(e,14),(s,567)]:
        f=np.cumsum(np.r_[0,x],dtype=np.int64)
        for k in range(1,21):
            n=1<<k
            target=(k+3)*n if x is b else (k+1)*n if x is d else (k-2)*n if x is e else 5*3**k
            assert (f[n:]-f[:-n]).min()*scale>=target
    print('every contained dyadic sliding window of length 2..2^20 passes')


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    fair()
    doubling()
    bounds(argv[1])

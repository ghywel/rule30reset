"""Check link on R415's saved centre. Only the two strict tests select endpoints."""
import hashlib
from pathlib import Path
import sys
import numpy as np
from scipy.ndimage import minimum_filter1d

data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=='5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604'
c,w,e,lf=(np.frombuffer(data,dtype='i1').reshape(-1,4)-48).T
assert np.all(lf==-38) and np.all((0<=c)&(c<=1))
assert np.array_equal(c[1:],w[:-1]^(c[:-1]|e[:-1]))
D=np.r_[np.int32(0),np.cumsum(2*c-1,dtype=np.int32)]


def first(d,B):
    # First start with strictly higher readings for B ticks.
    valid=d[:-B] < minimum_filter1d(d[1:],B,origin=-(B//2))[:len(d)-B]
    if not valid.any(): return None
    a=int(valid.argmax())
    assert d[a]<d[a+1:a+B+1].min()
    return a


for sign in (1,-1):
    d=sign*D
    for B in (4,10000,1000000,2000000,4000000,4432325,4432326):
        a=first(d,B)
        r=first(d[::-1],B)
        b=None if r is None else len(d)-1-r
        if a is None or b is None or a+B>=b:
            print(sign,B,'no ordered pair',a,b)
            continue
        if d[a]>=d[b]:
            i,j=a,a+1+int((d[a+1:b+1]<=d[a]).argmax())
        else:
            i,j=b-1-int((d[a:b][::-1]<=d[b]).argmax()),b
        assert a<=i and i+B<j<=b and d[i]==d[j]<d[i+1:j].min()
        print(sign,B,'a',a,D[a],'b',b,D[b],'return',i,j,'length',j-i)

# Check the height bound using the extremal readings and nearest level visits.
for N in (1000000,len(D)-1):
    d=D[:N+1]
    rise=d-np.minimum.accumulate(d)
    fall=np.maximum.accumulate(d)-d
    u=int(rise.argmax())
    v=int(fall.argmax())
    i=int(d[:u].argmin())
    j=int(d[:v].argmax())
    h=min(int(rise[u]),int(fall[v]))
    print('N',N,'rise',i,u,rise[u],'fall',j,v,fall[v],'height',h)
    # Find a completed excursion containing one of the extremal readings.
    for m,sign in ((u,1),(v,-1),(i,-1),(j,1)):
        x=sign*d
        left=np.flatnonzero(x[:m]==x[m]-h)
        right=np.flatnonzero(x[m:]==x[m]-h)
        if not left.size or not right.size: continue
        a,b=int(left[-1]),int(m+right[0])
        assert x[a]==x[b]==x[m]-h and x[a+1:b].min()>x[a] and x[a:b].max()==x[m]
        print('witness',a,m,b,'level',d[a],'peak/trough',d[m],'duration',b-a)
        break
    else: raise AssertionError()

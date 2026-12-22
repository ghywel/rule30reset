"""Did the one seed ever attain an exact half? R307 extend.cols and R364 rows.bin."""
import hashlib
import pathlib
import sys
import numpy as np
if not __debug__:
    raise SystemExit('enable assertions')

def load(arg,digest,dtype):
    data=pathlib.Path(sys.argv[arg]).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return np.frombuffer(data,dtype=dtype).reshape(-1,4 if arg==1 else 3)

a=load(1,'5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604','i1')
r=load(2,'8fcceadbc9b83f93f58fccc6f2b3fefbeb5a8959707ab96bbc79e6293b5529f5','<u4')
assert len(a)==12583168 and len(r)==8388608 and np.all(a[:,3]==10)
c,w,e=(a[:,j]-48 for j in range(3))
assert np.all((c==0)|(c==1)) and c.sum()==6295032
assert np.array_equal(c[1:],w[:-1]^(c[:-1]|e[:-1]))
b=np.r_[1,r[:,0]].astype(np.int64)
x=1
for t in range(16385):
    assert c[t]==((x>>t)&1) and b[t]==x.bit_count()
    x=x^((x<<1)|(x<<2))
print('Direct integer update agrees on row and centre, t=0 to 16384.')
print('First 64 centre bits', ''.join(map(str,c[:64])))

def report(what,score,offset):
    hits=np.flatnonzero(score==0)+offset
    print(what, 'cases',len(score),'exact',len(hits))
    if len(hits):
        print('first up to 12',*hits[:12], 'last up to 3',*hits[-3:])
    crosses=np.flatnonzero(np.sign(score[1:])*np.sign(score[:-1])<0)
    print('direct sign switches',len(crosses))
    if len(crosses):
        j=crosses[0]
        print('first switch',j+offset,score[j],score[j+1])
    return hits

s=np.cumsum(2*c-1,dtype=np.int64)
h=report('centre from t=0, N readings',s,1)
if len(h):
    first=h[0]
    print('first balanced centre, prefix through first return (capped at 100)', ''.join(map(str,c[:min(100,first)])))
    print('first/last centre return, black counts',int(c[:first].sum()),int(c[:h[-1]].sum()))
n=np.arange(len(b),dtype=np.int64)
m=2*b-(2*n+1)
assert np.all(m%2)
report('individual rows, t',m,0)
h=report('two consecutive complete rows, starting t',m[:-1]+m[1:],0)
if len(h):
    for i in sorted(set([h[0],h[-1]])):
        print('pair start, B1, W1, B2, W2',i,b[i],2*i+1-b[i],b[i+1],2*i+3-b[i+1])
z=np.cumsum(m,dtype=np.int64)
assert np.array_equal(z,2*np.cumsum(b)-(n+1)**2)
h=report('whole pyramid including founder, N rows',z,1)
if len(h):
    for i in sorted(set([h[0],h[-1]])):
        print('balanced triangle side and black count',i,b[:i].sum())

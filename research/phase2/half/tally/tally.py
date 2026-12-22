"""Exact integer readback. Arguments: bands.bin [R364 rows.bin R307 extend.cols]."""
import hashlib
import sys
import numpy as np
if not __debug__:
    raise SystemExit("enable assertions")

def load(path, cols, digest, dtype='<u4'):
    a = np.memmap(path, dtype, 'r').reshape(-1, cols)
    assert hashlib.sha256(a).hexdigest() == digest
    return a

a = load(sys.argv[1],4,'7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d')
N = len(a)
assert N == 2**24
B, C, H, center = a.T
if len(sys.argv)>2:
    old = load(sys.argv[2],3,'8fcceadbc9b83f93f58fccc6f2b3fefbeb5a8959707ab96bbc79e6293b5529f5')
    assert np.array_equal(old[:,0], B[1:len(old)+1])
    assert np.array_equal((B[1:-1][:len(old)]^B[2:][:len(old)])&1,old[:,2]&1)
    print('All archived 11 parities agree with population differences.')
    cols = load(sys.argv[3],4,'5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604','u1')
    assert np.array_equal(cols[:,0]-48, center[:len(cols)])
    print('Independent overlap OK: populations t=1..%d, centres t=0..%d' % (len(old),len(cols)-1))
# Right end of a row is bit zero. Python uses no time or space tiling.
x,cut,ring = 1,0,[0]*32
for t in range(16385):
    w=2*t+1
    if t and t%256==0:
        cut=w-(x^(ring[t%32]<<64)).bit_length()
    ring[t%32]=x
    assert tuple(a[t])==(x.bit_count(),cut,(x>>(w-cut)).bit_count(),(x>>t)&1)
    x ^= (x<<1)|(x<<2)
print('All four fields match direct Python rows t=0..16384.')
assert np.all(C[256:]>=C[:-256]) and np.all(H<=C)
assert np.all(C.reshape(-1,256)==C[::256,None])
assert np.all(H.reshape(-1,8,32)==H.reshape(-1,8,32)[:,:1,:])
# Accumulate by block to keep memory bounded.
D=np.zeros(N+1,'i8')
west=np.zeros(N//256+1,'i8')
for i in range(0,N,1<<18):
    j=i+(1<<18)
    D[i+1:j+1]=D[i]+np.cumsum(2*B[i:j].astype('i8')-1-2*np.arange(i,j))
    sm=(2*H[i:j].astype('i8')-C[i:j]).reshape(-1,256).sum(axis=1)
    west[i//256+1:j//256+1]=west[i//256]+sm.cumsum()
assert (2*int(B.sum())-N*N)==D[N]
print('N, area, black, white, D',N,N*N,int(B.sum()),N*N-int(B.sum()),D[N])
ties=np.flatnonzero(D[1:]==0)+1
switches=np.flatnonzero((D[1:-1]>0)!=(D[2:]>0))+1
assert len(ties)==0
print('ties',len(ties),'direct sign switches',len(switches))
for j in np.r_[switches[:2],switches[-2:]]:
    print('N D N+1 D',j,D[j],j+1,D[j+1])
print('near misses at even lengths (|D| <= 32)')
for j in 2*(1+np.flatnonzero(abs(D[2::2])<=32)):
    print(j,D[j],(j*j+D[j])//2,(j*j-D[j])//2)
print('minimum absolute gap on odd N>1')
j=3+2*abs(D[3::2]).argmin()
print(j,D[j])
print('all gaps of one cell',np.flatnonzero(abs(D)==1))
print('N, D, west, rest, min |D| for even N in (N/2,N] with argmin, max D for all N there')
for e in range(9,25):
    j=2**e
    w=west[j//256]
    best=j//2+2+2*abs(D[j//2+2:j+1:2]).argmin()
    print(j,D[j],w,D[j]-w,abs(D[best]),best,D[j//2+1:j+1].max())
# Any one of these fixed prefixes at its own base retains the same charge
# for every subsequent complete cycle of 32 rows.
charges=np.diff(west)//8
idx=charges.argmin()
for j in (idx,len(charges)-1):
    b=256*j
    cyc=2*H[b:b+32].astype('i8')-C[b:b+32]
    print('t, fixed width, cycle charge, mean charge/row',b,C[b],charges[j],charges[j]/32)
    print('phase margins',*cyc)
    assert cyc.sum()==charges[j]
    err=np.r_[0,cyc.cumsum()]*32-np.arange(33)*charges[j]
    print('most and least favourable partial cycle correction (numerator /32)',err.max(),err.min())

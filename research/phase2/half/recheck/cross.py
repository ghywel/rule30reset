"""Split the three observed clusters into a certified strip, remaining west and strict east."""
from hashlib import sha256
import sys
import numpy as np

data = np.memmap(sys.argv[1], '<u4', 'r').reshape(-1,4)
digest = sha256(data).hexdigest()
assert digest == '7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d'
print('bands', digest)
extra = np.fromfile(sys.argv[2], '<u4').reshape(-1,2)
n = len(extra)
print('east', n, sha256(extra).hexdigest())
assert n == 2**19 and np.array_equal(extra[:,0], data[:n,0])
b, w, west, centre = data[:n].astype('i8').T
e = extra[:,1].astype('i8')
t = np.arange(n, dtype='i8')
assert np.all(w <= t) and np.all(e <= t)
assert np.all((centre <= b-west-e) & (b-west-e <= t+1-w))
assert np.all(w[::256,None] == w.reshape(-1,256))

def cum(z):
    return np.r_[0,z.cumsum()]

d = cum(2*b-2*t-1)
settled = 2*west-w
assert np.all(settled.reshape(-1,8,32) == settled.reshape(-1,8,32)[:,:1,:])
s = cum(settled)
q32 = cum(settled.reshape(-1,32).sum(1).repeat(32))
phase32 = 32*s - q32
east = cum(2*e-t)
middle = cum(2*(b-west-e)-(t+1-w))
assert np.array_equal(d, s+middle+east)
assert not np.any(d[1:]==0)
switch = np.flatnonzero(np.sign(d[2:])!=np.sign(d[1:-1]))+2
assert len(switch)==69
print('tick intervals begin at 0, height N excludes tick N')
print('N D west mean*32 phase*32 remaining_west strict_east')
for c in np.split(switch,np.where(np.diff(switch)>1000)[0]+1):
    lo,hi = c[0],c[-1]
    z = slice(lo-1,hi+1)
    print('switches, first, last', len(c),lo,hi)
    print('min and max by component incl last row before start')
    for name,a in [('D',d),('settled',s),('middle',middle),('east',east),('outside',d-s)]:
        print(name,a[z].min(),a[z].max())
    for i in sorted(set([lo,hi,*[j for j in (49170,49185) if lo<=j<=hi]])):
        print(i,d[i],s[i],q32[i],phase32[i],middle[i],east[i])
    print('endpoint sign disagreements dropping one region, settled/middle/east',
          [int(np.count_nonzero(np.sign((d-a)[c])!=np.sign(d[c]))) for a in [s,middle,east]])
    print('switches with contribution directed against full step, settled/middle/east',
          [int(np.count_nonzero((a[c]-a[c-1])*np.sign(d[c])<0)) for a in [s,middle,east]])
print('strict east step aligned, zero, opposed across all switches')
alignment = (east[switch]-east[switch-1])*np.sign(d[switch])
print(*[np.count_nonzero(np.sign(alignment)==i) for i in (1,0,-1)])
print('two-row contributions 10000:100000, population variance per nonoverlapping block')
j = np.arange(10000,100000)
signals = [(a[2*j+2]-a[2*j])/(2*np.sqrt(j)) for a in (d,d-east,east,s,middle,d-s)]
for k in (1,4,16,64,256,1024,4096):
    print(k,len(j)//k,*['%.5f'%(v[:len(j)//k*k].reshape(-1,k).sum(1).var()/k) for v in signals])

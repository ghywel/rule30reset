# Independent numeric test of the S70 statements on the single seed.
from collections import Counter
N=6000
rows=[1]
for t in range(1500): r=rows[-1]; rows.append((r<<2)^((r<<1)|r))   # bit i of row t is column i - t
col=lambda t,z: (rows[t]>>(z+t))&1 if -t<=z<=t else 0
def strike(a,n):                                                    # cells of the strike from (a, a)
    t,z=a,a; out=[t]
    for _ in range(n):
        if col(t,z-1): z-=1
        else: t+=1
        out.append(t)
    return out
A=[strike(a,60) for a in range(1200)]
# order and shift: period 256 for the first 23 right diagonals, 64 for the first 14
assert all(A[a][d]<=A[a+1][d] for a in range(1199) for d in range(61))
assert all(A[a+64][d]==A[a][d]+64 for a in range(1100) for d in range(15))
assert all(A[a+256][d]==A[a][d]+256 for a in range(900) for d in range(24))
for P,d,want in ((8,4,3),(64,12,16),(256,21,58),(256,23,55)):
    apart=sum(A[a][d]!=A[a+1][d] for a in range(P)); occ=len({A[a][d]%P for a in range(P)})
    apart3=sum(A[a][d]!=A[a+1][d] for a in range(3*P)); assert apart==occ==want and apart3==3*want
print('apart = occupied rows for (P, d) = (8,4), (64,12), (256,21), (256,23): 3, 16, 58, 55')
# the count at depth 47 with period 2^18, with arrays instead of packed numbers
import numpy as np
P=1<<18; t=np.arange(P)
a=np.zeros(P,bool); b=np.ones(P,bool); occ=np.ones(P,bool)
arr=np.arange(P)
for d in range(47):
    g=a|b; c=np.concatenate(([False],np.logical_xor.accumulate(g)[:-1])); assert not (c[-1]^g[-1])
    arr=arr+(~c[arr%P])
    a,b=b,c
nxt=np.concatenate((arr[1:],[arr[0]+P]))
print('period 262144, depth 47: apart',int((arr!=nxt).sum()),'occupied rows',len(np.unique(arr%P)))
apart=np.nonzero(arr!=nxt)[0]
print('residues modulo 8 of launches still apart',sorted(set((apart%8).tolist())))
print('cuts 2, 4, 16, 196, 43944 modulo 8:',[e%8 for e in (2,4,16,196,43944)],'and E-1 among the launches still apart:',all((e-1) in set(apart.tolist()) for e in (2,4,16,196,43944)))

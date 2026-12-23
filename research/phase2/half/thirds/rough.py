"""Descriptive scale check on disjoint blocks strictly beyond the 64-cycle change."""
import math,sys
from collections import defaultdict
A=2**31
end=int(sys.argv[2])
assert A<end<=2**38 and end%A==0
prev={}
stats=defaultdict(lambda:[0,0,0,0,0,0,0])
with open(sys.argv[1]) as f:
    assert f.readline().strip()=='w,M,I,low,high'
    last=0
    for line in f:
        w,m,i=[int(x) for x in line.split(',')[:3]]
        assert w==last+65536
        last=w
        if w<A:continue
        if w==A:m0,i0=m,i
        for e in range(16,32):
            L=1<<e
            if w%L:break
            if w>A:
                mp,ip=prev[e]
                d=m-mp
                r=i-ip-L*mp
                s=stats[e]
                for a,b in enumerate((1,d>0,d==0,d*d,r*r,d,r)):s[a]+=b
            prev[e]=m,i
        if w==end:break
assert last==end
print('interval',A,end,'aggregate change in M64',m-m0,'in I64',i-i0)
print('signed mean per wheel', (m-m0)/64/(end-A))
print('signed black share minus half in parts per million', (m-m0)/128/(end-A)*10**6)
print('end displacement / sqrt(L/64)',(m-m0)/8/math.sqrt(end-A))
print('length n more_black balanced RMS_slope slope/fair RMS_area/fair')
for e,(n,pos,tie,ss,aa,total,sr) in stats.items():
    L=1<<e
    assert n*L==end-A and total==m-m0
    rms=math.sqrt(ss/n)/64
    irms=math.sqrt(aa/n)/64
    print(L,n,pos,tie,'%.5f %.5f %.5f'%(rms, rms/math.sqrt(L/64), irms/math.sqrt(L*(L+1)*(2*L+1)/384)))

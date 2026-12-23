"""Reconstruct the clock in Part II, including phase and index checks."""
from fractions import Fraction

# Low bit first from the western edge. An autonomous prefix.
x=1
mask=(1<<155000)-1
series={}
for t in range(200033):
    if t>=199968:
        series[t]=x
    x=((x<<2)^((x<<1)|x))&mask
for t in (199968,200000):
    diff=series[t]^series[t+32]
    w=(diff&-diff).bit_length()-1
    print('tick, matched width, speed',t,w,round(w/t,9))
    assert 87868<w<155000
for d in (53208,58287,87867):
    w=d+1
    mask=(1<<w)-1
    b=sum((series[199968+i]&mask).bit_count() for i in range(32))
    wheel=sum(((series[199968+i]>>d)&1)<<i for i in range(32))
    print('d, inclusive white-minus-black, wheel', d, w-2*b/32, hex(wheel))
v=Fraction(150389,199968)
for n in (2000000,16777216,656786944,779118336,874110976):
    print('N, reconstructed floor',n,int(v*n))
for speed in (v,Fraction(75685,100000),Fraction(757,1000)):
    print('speed and first late positive integral width / speed',speed,round(1171096582/speed))

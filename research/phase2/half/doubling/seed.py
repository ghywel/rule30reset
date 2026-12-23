"""Build 64-phase labels for first 87,868 wheels solely from the seed."""
import sys
import numpy as np
w=87868
mask=(1<<w)-1
x=1
for _ in range(117376):
    x=((x<<2)^((x<<1)|x))&mask
first=x
a=[]
for i in range(64):
    a.append(np.unpackbits(np.frombuffer(x.to_bytes((w+7)//8,'little'),dtype='u1'),bitorder='little')[:w])
    x=((x<<2)^((x<<1)|x))&mask
    if i==31:assert x==first
assert x==first
sys.stdout.buffer.write(np.packbits(np.array(a).T,axis=1,bitorder='little').tobytes())

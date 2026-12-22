"""Independent checks from a bit-string update and optional local reference files.
Arguments: rows.bin [directory of OEIS b-files [previous CSV archive]].
"""
import numpy as np
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('run with assertions enabled')
data=np.fromfile(sys.argv[1],'<u4').reshape(-1,3)
a=np.r_[1,data[:,0]].astype(np.int64)
t=np.arange(len(a))
# Python integers with the least significant bit on the right.
x=1
for j in range(1,16385):
    x=x^((x<<1)|(x<<2))
    mask=((1<<(2*j))-1)//3
    assert x.bit_length()==2*j+1 and x&1
    assert tuple(data[j-1]) == (x.bit_count(),(x&(2*mask)).bit_count(),(x&(x>>1)).bit_count())
print('Python integer replay of all three columns agrees through tick 16384.')
if len(sys.argv)>2:
    for code in ['070952','246023','246024','246026','246597']:
        I,y=np.loadtxt(Path(sys.argv[2])/('b'+code+'.txt'),dtype=np.int64).T
        if code=='070952': actual=a[I]
        if code=='246023': actual=a[2**I]
        if code=='246024': actual=a[I]-I
        if code=='246026':
            D=a-t
            idx=np.flatnonzero(np.r_[True,np.diff(np.maximum.accumulate(D))>0])
            actual=idx[I-1]
            assert np.array_equal(D[actual],np.loadtxt(Path(sys.argv[2])/'b246025.txt',dtype=np.int64)[:,1])
        if code=='246597': actual=a[2**I-1]
        assert np.array_equal(actual,y),code
        print('OEIS A'+code+(' and A246025' if code=='246026' else ''),len(I),'terms agree.')
if len(sys.argv)>3:
    import gzip
    with gzip.open(sys.argv[3],'rt') as f:
        old=np.loadtxt(f,delimiter=',',dtype=np.int64,skiprows=1,usecols=(0,3,6,7))
    assert len(old)==2**20
    idx=old[:,0]
    assert np.array_equal(idx,t[1:1+2**20])
    assert np.array_equal(a[idx],old[:,2]) and np.array_equal(np.diff(a)[idx-1],old[:,3])
    assert np.array_equal(old[1:,1],a[idx[:-1]]-data[idx[:-1]-1,2])
    print('Prior census agrees for all populations, survivors and gains through tick 1048576.')

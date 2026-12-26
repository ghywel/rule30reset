"""Direct single seed. The trace with bit j is x=j-t at observation t."""
import numpy as np

limit = 131072
labels = np.fromfile('short.bin', dtype='<u4', count=limit)
assert len(labels) == limit
table = [int.from_bytes(np.packbits(((labels >> r) & 1).astype('u1'), bitorder='little'), 'little')
         for r in range(32)]
# One bit per currently occupied physical site in each bit-plane of its cumulative count.
planes = []
row = 1
cut = 1
for t in range(limit):
    carry = row
    for i in range(len(planes)):
        old = planes[i] << 1
        planes[i] = old ^ carry
        carry &= old
    if carry:
        planes.append(carry)
    delta = row ^ table[t%32]
    w = (delta & -delta).bit_length()-1 if delta else limit
    cut = max(cut,t-w+1)
    N = t+1
    if N in (1024,16384,65536,131072):
        counts = np.zeros(2*N-1, dtype=np.int64)
        for i,p in enumerate(planes):
            raw = np.frombuffer(p.to_bytes((2*N+6)//8,'little'),dtype='u1')
            counts += np.unpackbits(raw,bitorder='little')[:2*N-1].astype(np.int64)<<i
        leads = 2*counts - (N-abs(np.arange(1-N,N)))
        if N >= 65536:
            assert leads.sum()=={65536:-156680,131072:304458}[N]
        K = N*75685//100000
        # Each site in west-to-east order has column length k=1,...,N-1.
        k = np.arange(N)
        sums = np.zeros((32,N),dtype=np.int64)
        for r in range(32):
            sums[r,1:]=np.cumsum(2*((labels[:N-1].astype('i8') >> ((k[:-1]+r)%32))&1)-1)
        model = sums[(-k)%32,k][1:]
        actual = leads[:N-1]
        safe = N-cut
        assert (model[:safe]==actual[:safe]).all()
        fourth = lambda x: sum(int(a)**4 for a in x)/N**3
        print('N',N,'safe',safe,'model width',K,'unequal sums inside model',np.sum(model[:K]!=actual[:K]))
        print('total, west actual, west model, certified part, middle, centre, east')
        print(*(round(fourth(x),10) for x in (leads,actual[:K],model[:K],actual[:safe],actual[K:],leads[N-1:N],leads[N:])))
    row = (row<<2) ^ (row | (row<<1))

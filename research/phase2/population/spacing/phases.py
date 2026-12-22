"""Measure the last 32-fold phase effect before and after removing the settled strip."""
import sys
import numpy as np
p = np.fromfile(sys.argv[1],'<u4').reshape(-1,3)[:,0].astype(np.int64)
rows = np.loadtxt(sys.argv[2],delimiter=',',skiprows=1,dtype=np.int64)
print('A, western width at A, lowest/highest whole phase %, lowest/highest remaining phase %, correlations at lag 32 (whole,remainder)')
for cut in rows.reshape(-1,32,4):
    A,C = cut[0,:2]
    assert np.all(cut[:,0]==A) and np.all(cut[:,1]==C)
    assert np.array_equal(cut[:,2],np.arange(32))
    assert A*2<=len(p)
    # Incoming ticks A+1 through 2A inclusive. Each row is grouped by its own t mod 32.
    t=np.arange(A+1,2*A+1)
    width=2*t+1
    b=p[A:2*A]
    west=cut[t%32,3]
    full=2*b-width
    rest=full-2*west+C
    assert np.all(abs(rest)<=width-C)
    def phases(x):
        return np.roll(np.mean(x.reshape(-1,32),axis=0),1)
    allpos=100*phases(full>0)
    rempos=100*phases(rest>0)
    def corr(x):
        return np.corrcoef(x[:-32],x[32:])[0,1]
    print(A,C,*[f'{x:.6f}' for x in (min(allpos),max(allpos),min(rempos),max(rempos),
                    corr(full/np.sqrt(width)),corr(rest/np.sqrt(width-C)))])
    if A==2**22:
        print('On phases 18 then 19, black followed immediately by white, out of',len(full[17::32]))
        print(int(np.sum((full[17::32]>0)&(full[18::32]<0))))
        print('Phase, #rows, #black majorities, whole %, mean black margin, repeated prefix margin, remainder mean margin, remainder % with black majority, remainder ties')
        for r in range(32):
            j=(r-1)%32
            f=full[j::32]
            y=rest[j::32]
            print(r,len(f),(f>0).sum(),f'{allpos[r]:.6f} {f.mean():.4f}',2*cut[r,3]-C,
                  f'{y.mean():.4f} {rempos[r]:.6f}',(y==0).sum())
        print('Correlation of means of the 32 phases with prefix margins')
        print(f'{np.corrcoef(phases(full),2*cut[:,3]-C)[0,1]:.6f}')

print('A, black majority % on phases 18 and 19 of (A,2A]')
for j in range(15,23):
    a=2**j
    b=p[a:2*a]>np.arange(a+1,2*a+1)
    print(a,*[f'{100*b[r-1::32].mean():.4f}' for r in [18,19]])

"""Fit a local lag without access to the block totals. Diagnostic, not a live forecast."""
import numpy as np
from analyse import V, CUT, H, rms, corr

b=np.loadtxt('blocks.txt',dtype='i8')[:-1]
w=np.loadtxt('wheels.txt',dtype='i8')[:-1]
n=b[:,0]
y=b[:,12:]/(H//64)
y-=y.mean(axis=1,keepdims=True)
lo,hi=[np.searchsorted(n,t) for t in (2539454464,2807889920)]
assert n[hi]-n[lo]==4096*H
# Fit on each group of near-identical ages. Fractional shifts interpolate between
# neighbouring predictions. Ignore endpoints. No data on either side of the block
# is used to choose a lag except in the deliberately delayed control.
for k,v in enumerate(V):
    x=w[:,3+64*k:67+64*k].astype(float)
    x-=x.mean(axis=1,keepdims=True)
    delta=np.diff(w[:,1+k]/(64*v),prepend=0)
    gap=np.diff(b[:,1],prepend=0)-delta
    shifts=np.arange(-3,13.001,.125)
    span=np.arange(16,len(n)-16)
    cost=np.empty((len(shifts),len(span)))
    for j,h in enumerate(shifts):
        m=int(np.floor(h))
        # L2 loss quadratic in fractional part on each segment.
        if h==m:
            r=y[span]-x[span-m]
            step=x[span-m]-x[span-m-1]
            a=np.sum(r*r,axis=1)
            f=2*np.sum(r*step,axis=1)
            g=np.sum(step*step,axis=1)
        cost[j]=a+(h-m)*(f+(h-m)*g)
    for size in (64,256,1024):
        L=len(span)//size*size
        idx=span[:L]
        loss=cost[:,:L].reshape(len(shifts),-1,size).sum(axis=2)
        lag=shifts[loss.argmin(axis=0)]
        ii=idx.reshape(-1,size)[:,size//2]
        print('speed,group',v,size,'lags at equally spaced groups',lag[::max(1,len(lag)//10)])
        print('median lag near 1B and 2.75B',*[np.median(lag[abs(n[ii]-t)<1e8]) for t in (1e9,2.75e9)])
        for delay in (0,1):
            shift=np.repeat(np.roll(lag,delay),size)
            correction=np.interp(idx-shift,np.arange(len(delta)),delta)-delta[idx]
            test=n[idx]>CUT+H*size
            orig=gap[idx][test]
            corrected=orig-correction[test]
            scale=np.sqrt((2.*n[idx][test]-H)*H)
            m=(idx>lo)&(idx<=hi)
            assert m.sum()==4096
            print('delay',delay,'var',np.var(orig/scale),np.var(corrected/scale),
                  'lag1',corr(corrected[:-1]/scale[:-1],corrected[1:]/scale[1:]),
                  'fall, correction, new fall',gap[idx[m]].sum(),correction[m].sum(),(gap[idx]-correction)[m].sum())

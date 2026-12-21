"""Report a fixed-site census and separate the repeating western prefix."""
import gzip
import sys
import numpy as np


def corr(x, k=1):
    return np.corrcoef(x[k:], x[:-k])[0,1]


def details(path, regions, export):
    p,l,h,twin = np.fromfile(path, '<u4').reshape(-1,4).astype('i8').T
    m=len(p)
    assert m == 2**20
    t=np.arange(1,m+1)
    w=2*t+1
    prev=np.r_[1,p[:-1]]
    b=p-l
    d=prev-l
    e=w-prev-b
    g=b-d
    assert (p==3*l-2*h).all() and (p==prev+g).all()
    assert (np.minimum(e,d)>=0).all() and (b>=2*twin+2).all()
    assert (b+l+d+e==w).all() and (b%2==0).all()
    z=(p-w/2)/np.sqrt(w)
    rate=(g-1)/np.sqrt(w)
    print('single seed. tick width born lived died empty alive net 101 twin_pairs')
    for i in [*range(1,17),*(2**k for k in range(5,21)),1000000]:
        print(*(a[i-1] for a in (t,w,b,l,d,e,p,g,h,twin)))
    print('totals width born lived died empty alive net 101 twin_pairs')
    print(*(a.sum() for a in (w,b,l,d,e,p,g,h,twin)))
    print('event shares and twins among births')
    print(' '.join(f'{x:.10f}' for x in [*(a.sum()/w.sum() for a in (b,l,d,e)),2*twin.sum()/b.sum()]))
    print('growth, same, contraction, interior_net, per_tick_total_net')
    print((g>0).sum(), (g==0).sum(), (g<0).sum(), (g-2).sum(), f'{g.mean():.9f}')
    print('max_growth_tick change max_loss_tick change')
    print(1+np.argmax(g),g.max(),1+np.argmin(g),g.min())
    nz=g[1:]*g[:-1]!=0
    print('consecutive nonzero changes with opposite sign', int((g[1:]*g[:-1]<0).sum()), 'of', int(nz.sum()))
    print('doubling bands (n/2,n]. n B/w L/w D/w E/w alive/w mean_B mean_D mean_G sd_G mean_abs_G sd_stdPop sd_stdG corr_stdPop_lag1 corr_stdPop_lag32 p_shrink')
    for k in range(6,21):
        n=1<<k
        j=slice(n//2,n)
        vals=[*(a[j].sum()/w[j].sum() for a in (b,l,d,e,p)),b[j].mean(),d[j].mean(),g[j].mean(),
              g[j].std(),np.abs(g[j]).mean(),z[j].std(),rate[j].std(),corr(z[j]),
              corr(z[j],32) if k>6 else float('nan'), (g[j]<0).mean()]
        print(n,*('%.7f'%x if np.isfinite(x) else 'na' for x in vals))
    print('last 65536. normalised population correlation by lag')
    for k in (1,2,3,4,8,16,31,32,33,64,128,256,512,1024,2048):
        print(k,f'{corr(z[-65536:],k):.7f}')
    print('western split. end parent width fraction missing_black_per_cycle lag32 correlations total remainder, for each of population born lived died empty net')
    end,tt,v,west,live,out=np.loadtxt(regions,dtype='i8').T
    for n in sorted(set(end)):
        band=(end==n)
        r=tt[band]-1
        assert np.array_equal(r,np.arange(n-n//16,n))
        width=v[band][0]
        assert (v[band]==width).all()
        wp,wl=west[band],live[band]
        old=np.roll(wp,1)-out[band]
        wb,wd=wp-wl,old-wl
        we=width-old-wb
        assert np.min([wb,wl,wd,we])>=0 and np.all(wb+wl+wd+we==width)
        assert (wb[:32]-wd[:32]).sum()==out[band][:32].sum()
        results=[]
        for a,y,u in zip((p,b,l,d,e,g),(wp,wb,wl,wd,we,wb-wd),(.5,.25,.25,.25,.25,0)):
            assert np.array_equal(y[32:],y[:-32]) and (a is g or (a[r]>=y).all())
            total=(a[r]-u*w[r])/np.sqrt(w[r])
            tail=(a[r]-y-u*(w[r]-width))/np.sqrt(w[r]-width)
            results.extend([corr(total,32),corr(tail,32)])
        print(n,r[0],width,f'{width/(2*r[0]+1):.7f}',out[band][:32].sum(),*('%.7f'%x for x in results))
    print('final western cycle. tick born lived died empty alive net')
    for i in range(32):
        print(r[i]+1,wb[i],wl[i],wd[i],we[i],wp[i],wb[i]-wd[i])
    if export:
        with gzip.GzipFile(filename=export,mode='wb',mtime=0,compresslevel=5) as f:
            f.write(b'tick,width,born,lived,died,empty,alive,net,interior_net,parent_101,twin_pairs\n')
            for row in zip(t,w,b,l,d,e,p,g,g-2,h,twin):
                f.write(('%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n'%row).encode('ascii'))


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    details(*sys.argv[1:3],sys.argv[3] if len(sys.argv)>3 else None)

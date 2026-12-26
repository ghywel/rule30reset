"""Windows snapshot of 2026-12-26. Run after replay.cpp and wheels.cpp, in scratch."""
import csv
import json
from pathlib import Path
import sqlite3
import sys
import numpy as np
from scipy.stats import rankdata

H = 65536
CUT = 1356007424
J = 2107985255
V = [.757, .75685]


def audit(folder, b):
    c = sqlite3.connect((folder.resolve() / 'census.sqlite3').as_uri() + '?mode=ro&immutable=1', uri=True)
    s = json.loads(c.execute('select state from checkpoints order by n desc limit 1').fetchone()[0])
    assert (s['n'], s['d']) == tuple(b[-1, :2]) == (2973040128, -735882839428)
    assert np.array_equal(b[:-1, :6], np.loadtxt(folder/'windows.csv', skiprows=1, delimiter=',', dtype='i8'))
    assert np.array_equal(b[:-1, :6], np.array(c.execute('select * from windows order by n').fetchall(), 'i8'))
    assert s['even'] + s['odd'] == list(b[-1, 2:6])
    assert (np.diff(b[:, 0], prepend=0)[:-1] == H).all() and b[-1, 0] % H == 65024
    assert (b[:, 12:].sum(axis=1) == np.diff(b[:, 1], prepend=0)).all()
    raw = Path('events.txt').read_text().splitlines()
    for k, f, key in [('cross','crossovers','crosses'),('near','near-misses','near'),('tie','ties','ties')]:
        events = [tuple(map(int,(n,x,y))) for n,kind,x,y in map(str.split, raw) if kind==k]
        assert len(events) == s[key]
        assert events == [tuple(map(int,e)) for e in c.execute(
            'select n, previous, d from events where kind=? order by n', (k,))]
        with (folder/(f+'.csv')).open() as stream:
            rows = list(csv.DictReader(stream))
        assert events == [(int(r['rows']),int(r['previous_lead']),int(r['lead'])) for r in rows]
        for (n,x,y), r in zip(events, rows):
            assert (n*n+y)//2 == int(r['black']) and (n*n-y)//2 == int(r['white'])
            assert n-1 == int(r['tick']) and r['parity']==('even','odd')[n%2]
        print(f, len(events))
        if k == 'cross':
            groups = np.split(np.array(events), np.where(np.diff([e[0] for e in events])>10000)[0]+1)
            for group in groups:
                print(len(group), group[0], 'to', group[-1])
    for k in [0,1]:
        pair=b[:,2+2*k:4+2*k]
        print('closest',k,pair[abs(pair[:,1]).argmin()])
    for idx in [6,8]:
        i=np.argmin(b[:,idx+1]) if idx==6 else np.argmax(b[:,idx+1])
        print('extreme', b[i,idx:idx+2])
    for a in (1e6,1e7,1e8,5e8,1e9,1.5e9,2e9,2.5e9):
        # Include the entire block containing a. At most H-1 additional earlier rows.
        x,d = b[b[:,0]>=a,10:12].T
        f = 5e8*d/x**2
        i = abs(f).argmax()
        print('max absolute departure incl boundary block at',int(a),'at',x[i],d[i],'signed ppb',f[i])
    c.close()


def rms(x):
    return np.sqrt(np.mean(x**2))


def corr(x,y):
    return np.corrcoef(x.ravel(), y.ravel())[0,1]


def stats(q):
    z = (q-q.mean())/q.std()
    return np.round([q.mean(), q.var(), corr(q[1:],q[:-1]), corr(z[1:]**2,z[:-1]**2),
                     (z**3).mean(),(z**4).mean()-3,(q>0).mean(),(q[1:]*q[:-1]>0).mean()],6)


def model(b,w):
    n, d = b[:,:2].T
    assert (n==w[:,0]).all()
    f = w[:,1:3].T / (64*np.array(V)[:,None])
    gain = np.diff(d)
    a = np.diff(n*n).astype(float)
    for k,v in enumerate(V):
        e = d-f[k]
        i = e.argmax()
        print('speed',v,'gap peak',n[i],e[i],'D',d[i],'last',n[-1],f[k,-1],e[-1])
        changes=np.flatnonzero(e[1:]*e[:-1]<0)
        print('last opposite signs of error',n[changes[-1]:changes[-1]+2])
        print('gap rms / D rms',rms(e)/rms(d.astype(float)))
        print('n, D, gap at nearest samples')
        for t in [1.3e9,1.75e9,2.25e9,2.54e9,2.6e9,2.7e9,2.785e9,2.81e9,2.9e9]:
            j=abs(n-t).argmin()
            print(n[j],d[j],round(e[j]))
        # Fixed-size increments, excluding the first window from the seed and final partial.
        q = np.diff(e)[:-1]/np.sqrt(a[:-1])
        t = n[1:-1]
        print('start,end,count; mean,var,r1,r1(squared),skew,excess,positive,same')
        for lo,hi in [(0,3e9),(0,1e9),(1e9,2e9),(2e9,3e9),(0,CUT),(CUT,3e9),
                      (0,J/V[1]),(J/V[1],3e9)]:
            mask = (n[:-2]>=lo) & (t<=hi)
            print(int(lo),int(hi),mask.sum(),stats(q[mask]))
        print('variance ratios, nonoverlap lengths 2 through 1024')
        print([round(float(q[:len(q)//h*h].reshape(-1,h).sum(axis=1).var()/(q.var()*h)),4)
               for h in 2**np.arange(1,11)])
        tr=q[t<=CUT]
        te=q[n[:-2]>=CUT]
        beta = (tr[:-1]@tr[1:])/(tr[:-1]@tr[:-1])
        mse=(te[1:]**2).mean()
        print('fixed one-step slope',beta,'test mse',mse,'gain %',100*(1-((te[1:]-beta*te[:-1])**2).mean()/mse))
        i=np.argmax(abs(e[4096:-1]-e[:-4097]))
        print('biggest 4096-window change',n[i],n[i+4096],e[i+4096]-e[i])
    print('Best lag of .757 forecast gains in complete 100M stretches')
    delta = np.diff(f[0])
    for lo in range(0,2900000000,100000000):
        ids = np.flatnonzero((n[:-1]>=lo)&(n[1:]<=lo+100000000))
        ids=ids[ids>=16]
        print(min(range(-4,16),key=lambda h:rms(gain[ids]-delta[ids-h])),end=' ')
    print()
    return d-f


def phases(b,w):
    n = b[:-1,0]
    t = n-H//2
    observed = b[:-1,12:]/(H//64)
    def half(x):
        return (x[:,:32]-x[:,32:])/2
    y = half(observed)
    for k,v in enumerate(V):
        pred = w[:-1,3+64*k:67+64*k].astype(float)
        x = half(pred)
        assert not x[t*v<J].any()
        print('phase model',v, 'start', J/v)
        print('from,to,blocks, RMS observed, predicted, mismatch, correlation, whole phase RMS error')
        for lo,hi in [(CUT,3e9),(2.6e9,2.78e9),(2.78e9,2.785e9),(2.785e9,2.79e9),
                      (2.79e9,2.8e9),(2.8e9,2.9e9),(2.9e9,3e9),(2.8e9,3e9)]:
            m=(t>=lo)&(t<hi)
            print(int(lo),int(hi),m.sum(),*[round(float(r),5) for r in (
                rms(y[m]),rms(x[m]),rms(y[m]-x[m]),corr(x[m],y[m]) if x[m].any() else 0,
                rms(observed[m]-pred[m]))])
        if k==1:
            for lo in np.arange(2778000000,2792000000,1000000):
                m=(t>=lo)&(t<lo+1000000)
                print(lo, round(rms(y[m])),round(rms(x[m])),round(rms(y[m]-x[m])))
            m=t>=2.8e9
            powers=np.array([rms(y[m]-half(np.roll(pred[m],i,axis=1))) for i in range(64)])
            print('phase shifts, best, runner-up, reversed',np.argmin(powers), np.sort(powers)[:2], powers[32])


def shuffle(e,n):
    # Post-hoc null check preserving short runs, with two-sided search over starts and durations.
    length=44800
    horizons=2**np.arange(6,15)
    scales=np.sqrt(np.diff(n*n)[:-1][-length:].astype(float))
    q=np.diff(e)[:-1][-length:]/scales
    def maxmoves(q):
        p=np.r_[0,np.cumsum(q*scales)]
        return [np.max(abs(p[h:]-p[:-h])) for h in horizons]
    for size in [64,256]:
        rng=np.random.default_rng(865023)
        groups=q.reshape(-1,size)
        data=np.array([maxmoves(q)]+[maxmoves(rng.permutation(groups).ravel()) for _ in range(2999)])
        ranks=rankdata(-data,axis=0,method='min')
        best=ranks.min(axis=1)
        print('shuffle at',size,'ranks',ranks[0],'as extreme at any scale',sum(best<=best[0]),'of',len(data))


if __name__=='__main__':
    b = np.loadtxt('blocks.txt',dtype='i8')
    w = np.loadtxt('wheels.txt',dtype='i8')
    audit(Path(sys.argv[1]),b)
    gap=model(b,w)
    phases(b,w)
    shuffle(gap[1],b[:,0])

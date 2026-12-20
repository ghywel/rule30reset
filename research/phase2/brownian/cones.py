"""Exact small-cone checks of the diffusion, area, gate and tracer formulas."""
from fractions import Fraction as F
import numpy as np


def rows(width, steps, lo=0, hi=None):
    # Arrays remain aligned to the initial position of the *western* foot.
    x = np.arange(1 << width if hi is None else hi, dtype=np.int64) if not lo else np.arange(lo,hi,dtype=np.int64)
    out = [x]
    for t in range(1, steps+1):
        x = (x ^ ((x >> 1) | (x >> 2))) & ((1 << (width-2*t))-1)
        out.append(x)
    return out


def mean(x):
    return F(int(x.sum()), x.size)


def moments(x):
    mu = mean(x[0])
    return mu, [mean(x[0]*y)-mu**2 for y in x]


def local():
    # Full cone for the two-site raw area increment at times 0 to 5.
    r = rows(16, 6)
    v = [(y >> (6-t)) for t,y in enumerate(r)]
    a = [2*(z&1)-1 for z in v]
    b = [2*((z >> 1)&1)-1 for z in v]
    j = [((z>>1)&3)==0 for z in v[:6]]
    f = [(a[t]*b[t+1]-b[t]*a[t+1])//2 for t in range(6)]
    h = [(z&7)==5 for z in v[:6]]
    assert all(np.array_equal(a[t]*b[t+1],2*j[t]-1) for t in range(6))
    for label,x,exp,expected in (
        ('101',h,F(1,8),[F(7,64),F(3,64),F(1,64),0,0,0]),
        ('area',f,F(-1,4),[F(7,16),0,F(1,32),0,0,0]),
        ('gate',j,F(1,4),[F(3,16),0,0,0,0,0])):
        mu, cov = moments(x)
        assert mu == exp and cov == expected
        print(label,mu,'covariances',*cov,'rate',cov[0]+2*sum(cov[1:]))
    assert not np.any(h[0] & ~h[1] & (h[2]|h[3]))
    triples = [mean(j[0] & j[k] & j[3]) for k in (2,1)]
    print("gate 1?11, 11?1", *triples)
    assert triples == [F(5,256), F(4,256)]
    p = [mean(j[0] & ~j[1] & j[2] & j[3]),mean(j[0] & j[1] & ~j[2] & j[3])]
    print('gate 1011, 1101',*p)
    assert p==[F(4,256),F(3,256)]
    for d in range(1,9):
        r=rows(2*d+1,d)
        print('ray',d,mean((2*(r[0]&1)-1)*(2*(r[d]&1)-1)))


def rankmod(array, p=65537):
    a = array.copy() % p
    i=0
    for j in range(len(a)):
        nz=np.flatnonzero(a[i:,j])
        if len(nz):
            k=i+nz[0]
            a[[i,k]]=a[[k,i]]
            a[i] = (a[i]*pow(int(a[i,j]),-1,p))%p
            a[i+1:] = (a[i+1:]-a[i+1:,j,None]*a[i])%p
            i+=1
    return i


def ranks():
    for w in range(1,8):
        m = 1<<w
        width = 3*w-2
        # Compute the integrated covariance of all pattern indicators by
        # brute-force lag counts. When lag=k, use only w+2k input cells.
        G=np.zeros((m,m),np.int64)
        for k in range(w):
            r=rows(w+2*k,k)
            a=(r[0]>>k)&(m-1)
            c=np.bincount(a*m+r[k],minlength=m*m).reshape((m,m))
            c = (c << (width-w-2*k))*m*m - (1<<width)
            G+=c if k==0 else c+c.T
        # Independently form the martingale transform. For every pattern
        # average over its first j sites, then subtract the j+1 average.
        r=rows(2*w-1,w-1)
        D=np.zeros((len(r[0]),m),np.int64)
        for j,z in enumerate(r):
            for k in (j,j+1):
                # At time j, site j has foot zero.
                observed = (z>>(k-j))&((m>>k)-1)
                D += ((1 if k==j else -1)*(m>>k))*(observed[:,None]==(np.arange(m)>>k))
        assert np.array_equal(G, (D.T@D) << (width-2*w+1))
        expected = 1 if w==1 else 3*(1<<(w-2))
        assert rankmod(G)==expected
        print('width',w,'rank mod 65537',expected,'of',m)


def paths(d, n):
    # All sites with positions |q|<=n-1 through physical tick d*(n-1)
    # fit this interval. Include 2 more sites if needed by the Gray check.
    rad=(d+1)*(n-1)
    w=2*rad+1
    N=1<<w
    laws=[np.zeros(1<<n,np.int64) for b in (0,1)]
    grid=np.zeros((1<<n,2),np.int64)
    for i in range(0,N,1<<17):
        rs=rows(w,d*(n-1),i,min(N,i+(1<<17)))[::d]
        for b in (0,1):
            pos=rad
            hist=0
            for r in rs:
                east = ((r>>pos)&1)==b
                hist = 2*hist+east
                pos = pos + 2*east - 1 - d
            laws[b]+=np.bincount(hist,minlength=1<<n)
        if d==1:
            code=0
            for t,r in enumerate(rs):
                v=r>>(rad-2*t)
                code=2*code+(v&1)
            grid+=np.bincount(2*code+((v&6)==0),minlength=2<<n).reshape(-1,2)
    if d==2:
        assert all(np.all(a==N//(1<<n)) for a in laws)
        print('slow tracer',N,'rows',1<<n,'transcripts per convention, all equal')
        return
    assert np.all(grid.sum(axis=1)==N//(1<<n))
    for code,(no,yes) in enumerate(grid):
        p=F(1,4)
        for k in range(n-1,0,-1):
            p=(1-p)/2 if (code>>k)&1 else p/2
        assert F(int(yes),int(no+yes))==p
    assert len(set(grid[:,1]))==1<<(n-1)
    print('west forecast',N,'rows',1<<n,'histories',1<<(n-1),'distinct probabilities')
    for b,law in enumerate(laws):
        def mass(word):
            j=int(word,2)
            step=1<<(n-len(word))
            return int(law[j*step:(j+1)*step].sum())
        for k in range(n-1):
            pred=F(1,4<<k) if b==1 else F(1,3)-F(-1,2)**k/12
            u='0'*k+'1'
            assert F(mass(u+'1'),mass(u))==pred
            if 1<=k<=n-3:
                assert F(mass('1'+u+'1'),mass('1'+u))==pred
            print('right on',b,'after',k,'lefts',pred)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    local()
    ranks()
    paths(1,6)
    paths(2,4)

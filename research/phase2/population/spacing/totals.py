"""Repeatable long-run statistics. Only full bands ending at powers of two."""
import sys
import numpy as np

if not __debug__:
    raise SystemExit('run with assertions enabled')
n = int(sys.argv[1])
assert n == 1 << (n.bit_length()-1) and 64 <= n <= 2**24
records = np.fromfile(sys.argv[2], '<u4', count=3*n).reshape(n, 3)
p, odd, u = records.astype(np.int64).T
t = np.arange(1, n+1)
w = 2*t+1
e = p-t-1
margin = 2*e+1
h = 2*odd-e
m = u-e
assert np.all((h>=m)&(m>=np.abs(e))) and np.all(h<=2*t)
growth = np.diff(p,prepend=1)
assert int(growth.sum())==p[-1]-1
assert np.all((growth[1:]+u[:-1])%2==0) and np.min(growth[1:]+u[:-1])==2
# OEIS A246023 and A246597, B(2^j) and B(2^j-1)
for j,z,before in [(20,1048630,1047850),(21,2097291,2097353),(22,4195039,4192505),(23,8387885,8384471)]:
    if 2**j<=n: assert p[2**j-1]==z and p[2**j-2]==before
if n>=7855858: assert e[7855858-1]==10131
print('Endpoint tick, black, white, excess, black %, net since seed per tick, last change, black % in triangle incl seed')
total=1
for j in range(n.bit_length()):
    end=2**j
    a=end-1
    total+=int(p[end//2:end].sum())
    print(end,p[a],end-e[a],e[a],f'{100*p[a]/w[a]:.8f} {1+e[a]/end:.10f}',growth[a],f'{100*total/(end+1)**2:.9f}')
assert total==p.sum()+1
print('Cumulative, incl seed: black, white, sites, excess over sum of alternating ideals')
print(total,(n+1)**2-total,(n+1)**2,total-(n+1)*(n+2)//2)
print('For incoming ticks 1 to N, rows black majority, white majority, black by one, white by one, mean row share %, mean absolute tick change')
print(int((e>=0).sum()),int((e<0).sum()),(e==0).sum(),(e==-1).sum(),f'{100*(p/w).mean():.9f}',f'{np.abs(growth).mean():.5f}')
for name,sel in [('black majority',e>=0),('white majority',e<0),('one extra black',e==0),('one extra white',e==-1)]:
    edges=np.flatnonzero(np.diff(sel,prepend=False,append=False))
    lengths=edges[1::2]-edges[::2]
    j=int(np.argmax(lengths))
    print(name, 'first',*(np.flatnonzero(sel[:1000])+1)[:7],'last',edges[-1],'max run length',lengths[j], 'first such interval',edges[2*j]+1,edges[2*j+1], 'runs this long',np.sum(lengths==lengths[j]))
print('Doubling bands T/2 < t <= T. T, net/tick, black-majority %, odd-tick %, even-tick %, B by one, W by one, sd(excess/sqrt(t)), sd(rate), mean abs change')
for j in range(6,n.bit_length()):
    q=2**j
    sl=slice(q//2,q)
    a=e[sl]
    print(q,f'{growth[sl].mean():.9f} {100*(a>=0).mean():.5f} {100*(a[::2]>=0).mean():.5f} {100*(a[1::2]>=0).mean():.5f}',(a==0).sum(),(a==-1).sum(),f'{(a/np.sqrt(t[sl])).std():.6f} {(a/t[sl]).std():.8f} {np.abs(growth[sl]).mean():.4f}')
print('Same bands. T, minimum, 2.5%, median, 97.5%, maximum of row black share %, endpoint-mean rate min and max, RMS excess')
for j in range(6,n.bit_length()):
    q=2**j
    sl=slice(q//2,q)
    v=1+e[sl]/t[sl]
    print(q,*[f'{z:.7f}' for z in np.quantile(100*p[sl]/w[sl],[0,.025,.5,.975,1])],f'{v.min():.9f} {v.max():.9f} {np.mean(e[sl]**2)**.5:.4f}')
sl=slice(n//2,n)
for label,measure in [('excess',e),('net',growth),('share',100*p/w),('rate',1+e/t)]:
    for name,offset in [('min',np.argmin(measure[sl])),('max',np.argmax(measure[sl]))]:
        i=n//2+offset
        print('last band',label,name,f'{measure[i]:.9f}', 'at',i+1,'black',p[i],'white',w[i]-p[i], 'excess',e[i])
print('last band correlations of excess/sqrt(t)')
a=e[sl]/np.sqrt(t[sl])
for lag in [1,2,3,4,8,16,32,64,128,256,1024]:
    print(lag,f'{np.corrcoef(a[:-lag],a[lag:])[0,1]:.6f}')
print('last band, t mod 32, % black majority, mean excess, mean Hamming minus t')
for r in range(32):
    a=e[n//2+(r-1)%32::32]
    b=(h[sl]-t[sl])[(r-1)%32::32]
    print(r,f'{100*(a>=0).mean():.5f} {a.mean():.4f} {b.mean():.4f}')
print('last band mean mismatched site %, equal bonds %, mismatch % on exact ideal counts only')
for sel in [t>n//2,(t>n//2)&(e==0)]:
    print(int(sel.sum()),f'{100*(h[sel]/w[sel]).mean():.7f} {100*(m[sel]/t[sel]).mean():.7f}')
print('One extra cell. E, cutoff (excluded), number, mean H% from majority-first ruler, last tick, Hamming, next gain')
for a in [0,-1]:
    for cutoff in [0,n//2]:
        k=np.flatnonzero((e==a)&(t>cutoff))
        if len(k):
            mismatch=h[k] if a==0 else w[k]-h[k]
            assert np.all(mismatch % 2==0)
            i=k[-1]
            print(a,cutoff,len(k),f'{100*(mismatch/w[k]).mean():.7f}',t[i],mismatch[-1],
                  growth[i+1] if i+1<n else 'unobserved')
    indices=np.flatnonzero(e[:-1]==a)
    print('E',a,'next growth, mean, min, max, returned to E=0',growth[indices+1].mean(),growth[indices+1].min(),growth[indices+1].max(),(e[indices+1]==0).sum())
print('Last band by black minus white. Signed margin from, to, rows, min, mean, max H% from black-first alternation')
cat=margin[sl]
frac=100*h[sl]/w[sl]
nobs=0
for lower,upper in [(-2*n,-101),(-99,-11),(-9,-3),(-1,-1),(1,1),(3,9),(11,99),(101,2*n)]:
    rates=frac[(cat>=lower)&(cat<=upper)]
    nobs+=len(rates)
    if len(rates):
        print(lower,upper,len(rates),*[f'{z:.7f}' for z in (rates.min(),rates.mean(),rates.max())])
assert nobs==len(cat)
print('last band black share outside 49.9% to 50.1%, row count')
print(np.sum(np.abs(p[sl]/w[sl]-.5)>.001))
if len(sys.argv)>3:
    moves=np.loadtxt(sys.argv[3],dtype=np.int64,delimiter=',',skiprows=1,ndmin=2)
    moves=moves[moves[:,0]<=n]
    T,H,S,D,M,F,C,Fixed=moves.T
    assert np.array_equal(T,np.flatnonzero(e==0)+1)
    assert np.array_equal(H,h[T-1])
    assert np.all((S>=H//2) & (S>=np.abs(F)))

    I=T<n
    assert np.all(S[I]>=np.maximum(growth[T[I]]-2,3*(2-growth[T[I]])))
    print('Exact ideal count. tick, Hamming, swaps, squared displacement, max displacement, signed displacement, prefix excess at centre, fixed particles')
    for j in list(range(min(len(T),7)))+list(np.searchsorted(T,[2**a for a in range(17,n.bit_length())],side='right')-1):
        print(*moves[j])
    print('Over matched rows, cutoff, number, mean H%, mean number of reversals/t, mean swaps/width^1.5, mean squared displacement relative to shuffled expectation')
    for j in range(8,n.bit_length()):
        z=T<=2**j
        print(2**j,z.sum(),*[f'{v[z].mean():.7f}' for v in (100*H/(2*T+1),m[T-1]/T,S/(2*T+1)**1.5,3*D/(T*(T-1)))])

if len(sys.argv)>4:
    import csv
    with open(sys.argv[4],'x',newline='') as f:
        table=csv.writer(f,lineterminator='\n')
        table.writerow(['row_from_seed','updates','width','black','white','black_minus_white','majority',
                        'black_percent','mean_growth_from_seed','changed_from_majority_first',
                        'changed_percent','next_gain'])
        for i in np.flatnonzero(np.abs(margin)==1):
            mismatches=h[i] if margin[i]>0 else w[i]-h[i]
            table.writerow([t[i]+1,t[i],w[i],p[i],w[i]-p[i],margin[i],'black' if margin[i]>0 else 'white',
                            f'{100*p[i]/w[i]:.8f}',f'{1+e[i]/t[i]:.10f}',mismatches,
                            f'{100*mismatches/w[i]:.8f}',growth[i+1] if i+1<n else ''])

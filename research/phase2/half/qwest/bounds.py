"""Bounds and exact delayed readings conditional on Cappallo v2's front and labels."""
from hashlib import sha256
from pathlib import Path
import numpy as np

J = 2107985255
log = Path('gpu_main.log').read_bytes()
assert sha256(log).hexdigest()=='9173b7722d13bedd8027345e702a6cd33ffa2e10e4b95bdbdd556bdd42af7b44'
pairs = sorted((int(r[1]),int(r[3])) for row in log.splitlines()
               if (r:=row.split())[0] in (b'SAMPLE', b'COL'))
assert pairs[0]==(0,0) and pairs[-1][0]>=J
bands=[(i+1,j+1,t) for (i,s),(j,t) in zip(pairs,pairs[1:]) if i<j]
assert all(s<=t and j-i<=65536 for (i,s),(j,t) in zip(pairs,pairs[1:]))
results=Path('phase.txt').read_text().splitlines()
sums={int(r[1]):int(r[5]) for line in results if (r:=line.split())[0]=='N'}
for line in results:
    r=line.split()
    if r[0]=='width' and int(r[1]) in (1026293033,J):
        print('Windows endpoint',r[1],r[3],int(r[3])/2973040128**3)
        if int(r[1])==J:
            sums[2973040128]=int(r[3])
assert set(sums)=={65536,131072,262144,524288,1048576,64000000,500000000,
                   539807776,1000000000,2000000000,2785200000,2973040128}
assert b'COL 1420878969 tau 1877349410 word 6cbda3536cbda353' in log
def fourth(seq):
    return sum(int(x)**4 for x in seq)
for n,total in sorted(sums.items()):
    if n<64000000:continue
    K=min(J, n*75685//100000)
    D=n-K
    assert n%32==0
    relevant=[(a,min(b,K),t) for a,b,t in bands if a<K]
    # T_j is monotone. Every j in [a,b) has settled by t.
    upper=max(t-a for a,b,t in relevant)
    lower=max(t-j for j,t in pairs if j<K and t<=n)
    m=max(n, 32*((K+upper+31)//32))
    assert m%32==0 and m-K>=upper
    safe=min(K,n-max(min(n,t)-a for a,b,t in relevant))
    print('N',n,'K',K,'H bracket',lower,upper,'safe',safe,
          'later',m,'Q at later',total/m**3)
    if safe==K:
        print('exact',total/n**3)
        continue
    raw=np.fromfile(f'{n}.tail',dtype='<u4')
    assert raw.size==32+524288
    end=raw[:32].view('<i4').astype('i8')
    labels=raw[32:]
    base=K-len(labels)
    assert safe>=base
    # Recover S_r(i) for base <= i <= K from the endpoint and last increments.
    walk=np.empty((32,len(labels)+1),dtype='i8')
    walk[:,-1]=end
    for r in range(32):
        increments=2*((labels[::-1]>>r)&1).astype('i8')-1
        walk[r,-2::-1]=end[r]-np.cumsum(increments)
    k=np.arange(safe+1,K+1,dtype='i8')
    d=n-k
    model=walk[d%32,k-base]
    exact_part=total-fourth(model)
    known=model.copy()
    missing=np.zeros_like(d)
    for a,b,t in relevant:
        if t-a<=D:continue
        assert a>=base
        # Unknown cells lie at j in [a,min(b,k,t-d)).
        stop=np.maximum(a,np.minimum(np.minimum(b,k),t-d))
        known-=walk[d%32,stop-base]-walk[d%32,a-base]
        missing+=stop-a
    assert np.all(missing>0)
    # Missing signs can cancel down to parity, or all align.
    low=exact_part+fourth(np.maximum(k%2,abs(known)-missing))
    high=exact_part+fourth(abs(known)+missing)
    assert low<=total<=high
    print('Q exact part',exact_part/n**3,'total interval',low/n**3,high/n**3,
          'unknown cells',int(missing.sum()),'max in one column',int(missing.max()))

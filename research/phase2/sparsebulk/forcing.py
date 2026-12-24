"""Two-sided finite certificates. Phase index j means (time j mod L)."""
import numpy as np
from rings import orbit
from seam import tail

def cost(n,x,p,w):
    pre,rows=orbit(x,n)
    cyc=rows[pre:]
    C=np.array([r>>p&1 for r in cyc],dtype=np.int32)[:,None]
    E=np.array([r>>((p-1)%n)&1 for r in cyc],dtype=np.int32)[:,None]
    r=np.arange(1<<w,dtype=np.int32)[None,:]
    # Literal free exterior at every tick, including at the end.
    bad=(r&1)!=E
    ok=(C==1)|(~bad)
    J=np.arange(len(cyc))[:,None]
    N=(J+1)%len(cyc)
    S=[(((r<<1)|C)^(r|(r>>1)|(b<<(w-1))))% (1<<w) for b in (0,1)]
    # At time j, predecessor length a and successor length b.
    past=[ok]
    while True:
        v=np.zeros_like(ok)
        for s in S:
            v[N.repeat(1<<w,axis=1)[past[-1]],s[past[-1]]]=True
        v&=ok
        if np.array_equal(v,past[-1]):break
        past.append(v)
    future=[ok]
    while True:
        v=ok&(future[-1][N,S[0]]|future[-1][N,S[1]])
        if np.array_equal(v,future[-1]):break
        future.append(v)
    for k in range(len(past)+len(future)-1):
        for a in range(max(0,k-len(future)+1),min(len(past),k+1)):
            if not np.any(bad&past[a]&future[k-a]):
                return (k+1,a,k-a)
    return None

def report(n,x,W):
    pre,rows=orbit(x,n)
    print(n,x,'pre/P',pre,len(rows)-pre,flush=True)
    costs=[]
    for p in range(n):
        answers=[cost(n,x,p,w) for w in range(1,W+1)]
        candidates=[(v,w) for w,v in enumerate(answers,1) if v]
        if not candidates:
            print('unforced at',p,'through',W,flush=True)
            return
        costs.append(min(candidates))
    print('cost/past/future, width',costs,flush=True)
    print('sum',sum(a[0] for a,w in costs),'max',max(a[0] for a,w in costs),flush=True)
    w=max(w for a,w in costs)
    print('wall', [tail(n,x,k) for k in range(w)],flush=True)

if __name__=='__main__':
    for n,x,w in [(5,7,6),(4,1,6),(8,1,6),(10,1,6),(15,9,13)]:
        report(n,x,w)

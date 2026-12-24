"""Exhaust all layer sizes <=20 for the three still undecided dense orbits.
Require a genuine repeated G cycle, allowing either parity. We can work up
to a spatial rotation and a time shift of the periodic bulk."""
from pathlib import Path
from rings import orbit
from seam import succ

def survives(A,C,w):
    # Every closed deterministic orbit must survive this test. Keep the parity
    # and the last even reading. The only extra input on the right is now zero.
    mask=1<<(w-1)
    B={(j,r,u,e) for j,X in enumerate(A) for r in X for u in range(2) for e in range(2)}
    while True:
        Z=set()
        for j,r,u,e in B:
            b=bool(r&mask)
            if not b and (u or not e):continue
            y=succ(r,C[j],w)[0]
            s=((j+1)%len(C),y,1-u,e if u else int(b))
            if s in B:Z.add(s)
        if len(Z)==len(B):return next(iter(Z),None)
        B=Z

def test(n,x,wmax):
    pre,R=orbit(x,n)
    assert not pre
    times=set()
    for p in range(n):
        cols=[(r>>p&1,r>>((p-1)%n)&1) for r in R]
        times.add(min(tuple(cols[i:]+cols[:i]) for i in range(len(R))))
    active=[0]*wmax
    for cols in sorted(times):
        C,E=zip(*cols)
        # width zero would require an all-black C on odd clocks, or a C
        # with no zeros on one parity on even clocks, and a valid seam.
        if all(c or not e for c,e in cols):
            g=C*6
            assert not any(all(g[i] if i%2==k else g[i] or g[i-2]
                               for i in range(2,len(g))) for k in range(2))
        A=[{0} for _ in C]
        for w in range(1,wmax+1):
            A=[{r+(b<<(w-1)) for r in H for b in range(2) if w>1 or c or b==e}
               for c,e,H in zip(C,E,A)]
            # A cyclic path must have a next and a previous node in each layer.
            while True:
                k=sum(map(len,A))
                for i in reversed(range(len(C))):
                    B=A[(i+1)%len(C)]
                    A[i]={r for r in A[i] if any(y in B for y in succ(r,C[i],w))}
                for i in range(len(C)):
                    A[i]=A[i].intersection(y for r in A[i-1] for y in succ(r,C[i-1],w))
                if k==sum(map(len,A)):break
            assert all(A)
            if all(all((r&1)==e for r in H) for H,e in zip(A,E)):break
            active[w-1]+=1
            witness=survives(A,C,w)
            if witness:
                print('witness',w,cols,witness)
                return
    print('span',n,'clock',len(C),'cut types',len(times),'no join through',wmax,
          'unforced cuts',active,flush=True)

if __name__=='__main__':
    for line in Path('clocks.txt').read_text().splitlines():
        if 'open at' in line and line.split()[1]!='8':
            _,p,n,x,*_=line.split()
            test(int(n),int(x),20)

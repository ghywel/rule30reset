"""Prune a strip by allowing any exterior. Depth in the strip increases east."""
from rings import orbit,reps
from math import lcm

def succ(r,b,w):
    y=(((r<<1)|b)^(r|(r>>1)))&((1<<w)-1)
    return (y,) if (r>>(w-1)) else (y,y^(1<<(w-1)))

def force(n,x,pos,W):
    pre,rows=orbit(x,n)
    C=[(b>>pos)&1 for b in rows[pre:]]
    E=[(b>>((pos-1)%n))&1 for b in rows[pre:]]
    A=[{0} for _ in C]
    history=[]
    for w in range(1,W+1):
        if sum(map(len,A))>200000:return None,history
        A=[{r+(h<<(w-1)) for r in B for h in [0,1] if c or w>1 or h==e}
             for c,e,B in zip(C,E,A)]
        changed=True
        while changed:
            old=sum(map(len,A))
            for i in reversed(range(len(C))):
                B=A[(i+1)%len(C)]
                A[i]={r for r in A[i] if any(s in B for s in succ(r,C[i],w))}
            for i in range(len(C)):
                A[i]=A[i].intersection(s for r in A[i-1] for s in succ(r,C[i-1],w))
            changed=sum(map(len,A))!=old
        assert all(A)
        bad=sum(sum((r&1)!=e for r in B) for B,e in zip(A,E))
        history.append((sum(map(len,A)),bad))
        if not bad:return w,history
    return None,history

def tail(n,x,k):
    # The closest permanently matched site has depth k. Free bits 0..k-1.
    pre,rows=orbit(x,n)
    cyc=rows[pre:]
    best=0
    for i in range(len(cyc)):
        for p in range(n):
            b=[(cyc[(i+t)%len(cyc)]>>p)&1 for t in range(len(cyc))]
            e=[(cyc[(i+t)%len(cyc)]>>((p-1)%n))&1 for t in range(len(cyc))]
            for y in range(1<<k):
                r=y
                a=set()
                u=True
                t=0
                while True:
                    j=t%len(cyc)
                    z=(r,j,t%2,u)
                    if z in a:return 'cycle',i,p,y,t
                    a.add(z)
                    if not b[j] and (r>>(k-1) if k else 0)!=e[j]:break
                    c=r&1 if k else b[j]
                    if t%2:
                        if not c:break
                    else:
                        if not u and not c:break
                        u=c
                    r=(((r|(b[j]<<k))>>1) ^ (r|(r<<1)))&((1<<k)-1)
                    t+=1
                best=max(best,t)
    return best

if __name__=='__main__':
    for n,x in [(7,1),(8,1),(10,1),(15,9)]:
        print(n,x,flush=True)
        a=[]
        for p in range(n):
            w,history=force(n,x,p,20)
            a.append(w)
            if w is None:print('open',p,history,flush=True)
        print('least free widths',a,flush=True)
        print('short wall max', [tail(n,x,k) for k in range(max(i or 0 for i in a))],flush=True)

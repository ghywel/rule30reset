# Second implementation, plain integers: every ancestor of the black row to depth H, rows as bit rings (bit i = i cells west).
import sys
def preds(w,q):
    # x[i+1] = w[i] ^ (x[i] | x[i-1]), i counted west; state (x[i],x[i-1])
    def go(s,out=None):
        a,b=s
        for i in range(q):
            if out is not None: out.append(a)
            a,b=((w>>i)&1)^(a|b),a
        return (a,b)
    S=[(0,0),(0,1),(1,0),(1,1)]; f={s:go(s) for s in S}; seen=set(); r=[]
    for s in S:
        t=s
        for _ in range(12): t=f[t]
        if t in seen: continue
        out=[];u=t
        while True:
            seen.add(u); go(u,out); u=f[u]
            if u==t: break
        v=sum(b<<i for i,b in enumerate(out))
        if v: r.append((v,len(out)))
    return r
def fwd(v,q):
    M=(1<<q)-1; west=((v>>1)|((v&1)<<(q-1)))&M; east=((v<<1)|(v>>(q-1)))&M
    return west^(v|east)
H=int(sys.argv[1]); level=[(1,1)]; total=0; mx=0
for h in range(1,H+1):
    new=[]
    for w,q in level:
        for v,p in preds(w,q):
            assert fwd(v,p)==sum(w<<(q*k) for k in range(p//q)); new.append((v,p))
    level=new; total+=len(level); mx=max([mx]+[p for _,p in level])
    if h in (100,1000,2000,3000,4000,5000): print(h,'rows',len(level),'total',total,'largest period',mx,flush=True)

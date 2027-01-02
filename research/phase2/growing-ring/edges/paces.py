# Exact paces of an edge against disorder. paces.py RUNS ROW...   Start: the ring's pattern to the west, fair coins to the east, 1500 ticks. Then take the W cells from the first wrong cell on, with nothing assumed about the cells beyond, and follow ALL continuations.
# If every continuation keeps the first wrong cell at the same place at each tick, and after q ticks the whole set of windows is the same again at the same place of the ring's pattern,
# then the pace is exact for ever: k columns every q ticks, whatever lies to the east.
import random,sys
def loop(row):
    n=len(row); at={}; H=[]; x=tuple(row)
    while x not in at: at[x]=len(H); H.append(x); x=tuple(x[i-1]^(x[i]|x[(i+1)%n]) for i in range(n))
    return H[at[x]:]
def setup(row):
    R=loop(row); return len(R[0]),len(R),R
def follow(n,P,R,F,t,S,W,maxt,cap=60000):
    """S: set of windows (bit i = cell F+i). Returns (q, columns, sizes) or None."""
    hist={}; f0=F; seq=[]
    for step in range(maxt):
        key=(F%n,t%P,frozenset(S))
        if key in hist: s0,F0=hist[key]; return step-s0,F-F0,s0,max(seq[s0:]),F0-f0
        hist[key]=(step,F); seq.append(len(S))
        a=R[t%P]; b=R[(t+1)%P]; p2=a[(F-2)%n]; p1=a[(F-1)%n]; NF=None; out=set()
        for w in S:
            # extend by unknown cells until the new window is known
            stack=[(w,W)]
            while stack:
                v,m=stack.pop()                      # m known cells from F
                y=(v<<2)|(p1<<1)|p2                  # cells F-2 ..
                z=((y<<1)^(y|(y>>1)))>>1             # new cells F-1 .. valid up to F+m-2, bit0 = cell F-1
                k=0; lim=m                           # new cells F-1 .. F+m-2: m cells
                while k<lim and ((z>>k)&1)==b[(F-1+k)%n]: k+=1
                if k==lim or lim-k<W:
                    if m>W+24: return None
                    stack.append((v,m+1)); stack.append((v|(1<<m),m+1)); continue
                nf=F-1+k
                if NF is None: NF=nf
                elif NF!=nf: return None
                out.add((z>>k)&((1<<W)-1))
                if len(out)>cap: return None
        S=out; F=NF; t+=1
    return None
def sample(n,P,R,seed,T,W=140):
    rng=random.Random(seed); base=-20; x=[R[0][(base+i)%n] if base+i<0 else rng.getrandbits(1) for i in range(W)]
    for t in range(T+1):
        pat=R[t%P]; f=next((i for i in range(W) if x[i]!=pat[(base+i)%n]),None)
        if f is None: return None
        if t==T: return base+f,t,x[f:f+90]
        if f<10: x=[pat[(base-10+i)%n] for i in range(10)]+x[:W-10]; base-=10
        elif f>40: x=x[10:]+[rng.getrandbits(1) for _ in range(10)]; base+=10
        l=pat[(base-1)%n]; r=rng.getrandbits(1); y=[l]+x+[r]; x=[y[i-1]^(y[i]|y[i+1]) for i in range(1,W+1)]
if __name__=="__main__":
    for r in sys.argv[2:]:
        n,P,R=setup([int(c) for c in r]); res={}; none=0; runs=int(sys.argv[1])
        for seed in range(runs):
            s=sample(n,P,R,seed,1500)
            if s is None: none+=1; continue
            F,t,cells=s; got=None
            for W in range(2,23):
                got=follow(n,P,R,F,t,{sum(b<<i for i,b in enumerate(cells[:W]))},W,6*P*n if P*n<800 else 4000)
                if got: got=(got[0],got[1],W,got[3]); break
            if got is None: none+=1; continue
            k=(got[0],-got[1]); o=res.get(k,(0,99,0)); res[k]=(o[0]+1,min(o[1],got[2]),max(o[2],got[3]))
        print("%s  n=%d, %d ticks: "%(r if len(r)<34 else r[:30]+"..",n,P)+("; ".join("exactly %d west every %d ticks (%d runs, from %d known cells, at most %d windows)"%(k[1],k[0],v[0],v[1],v[2]) for k,v in sorted(res.items(),key=lambda z:-z[1][0])) or "no exact pace")+("; undecided %d"%none if none else ""),flush=True)

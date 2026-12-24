"""Direct simulation checks for the western-cut results. No wheel formula is used to get the charges.
R(t,c) = rayDefect x t c (steps (c-e) J t) obeys R(t,c) = nullDefect(t-1,c) - R(t-1,c-1) while the
ray has a step left, and 0 otherwise, straight from the two definitions."""
import numpy as np, random, sys
def run(bits, T, cuts, cols):
    """bits: row from its leftmost black cell (site 0). Returns spin of columns, charges, wheels."""
    W=len(bits); off=T+4; L=off+W+T+8
    x=np.zeros(L,dtype=np.int8); x[off:off+W]=bits
    site=np.arange(L)-off
    R={J:np.zeros(L,dtype=np.int64) for J in cuts}
    rest={(J,c):[] for J in cuts for c in cols}; wheels=np.zeros((T,max(cuts)+5),dtype=np.int8)
    for t in range(T):
        wheels[t]=x[off-t:off-t+wheels.shape[1]]
        for J in cuts:
            for c in cols: rest[J,c].append(2*int(x[off+c])-1-2*int(R[J][off+c]))
        l=np.roll(x,1); r=np.roll(x,-1)
        d=((l==1)&(x==0)&(r==0)).astype(np.int64)-((l==0)&(x==0)&(r==0)).astype(np.int64)
        for J in cuts: # steps at t+1 is positive iff t+1+site-J >= 2
            R[J]=np.where(t+1+site-J>=2, d-np.roll(R[J],1), 0)
        x=(l^(x|r)).astype(np.int8)
    return rest,wheels
def doublings(w,T,lo):
    out=[]; per=1
    for j in range(1,w.shape[1]-3):
        a=w[lo:,j]; b=w[lo:,j+1]
        if a.any(): continue
        for p in (1,2,4,8,16,32):
            if (b[p:]!=b[:-p]).all(): out.append((j,p))
    return out
def onset(w,j,p):
    T=len(w); bad=[t for t in range(T-p) if w[t,j] or w[t+p,j+1]==w[t,j+1]]
    return (bad[-1]+1) if bad else 0
def spread(v):
    s=np.concatenate([[0],np.cumsum(v)]); return int(s.max()-s.min())
if __name__=="__main__":
    T=3000; cols=[0,-37,-5,1,2,40,133]
    seed=[1]
    _,w=run(seed,T,[420],[0]); ds=doublings(w,T,2000); print("seed doublings (J,p):",ds)
    rest,w=run(seed,T,sorted({J+i for J,_ in ds for i in range(3)}),cols)
    for J,p in ds:
        S=onset(w,J,p)
        for i in range(3):
            row=[]
            for c in cols:
                a=2*(S+p+3)+J+abs(c); row.append(spread(rest[J+i,c][a:]))
            tot=np.cumsum(rest[J+i,0]); 
            print(f"J={J} p={p} S={S} cut {J+i}: largest window rest by column {row} bound {p+1};",
                  f"centre from tick 0: [{tot.min()}, {tot.max()}]", "" if p%2==0 else "  <- p odd, hypothesis fails")
    rng=random.Random(30); worst={}
    for k in range(20):
        bits=[1]+[rng.randint(0,1) for _ in range(rng.randint(1,60))]
        _,w=run(bits,T,[60],[0]); dd=[(J,p) for J,p in doublings(w,T,2000) if p%2==0]
        r,w=run(bits,T,sorted({J+i for J,_ in dd for i in range(3)}),cols)
        for J,p in dd:
            S=onset(w,J,p)
            for i in range(3):
                for c in cols:
                    m=spread(r[J+i,c][2*(S+p+3)+J+abs(c):]); assert m<=p+1,(bits,J,p,i,c,m)
                    worst[J,p,i]=max(worst.get((J,p,i),0),m)
    print("20 random rows, all columns: worst rest by (J,p,i):",worst)

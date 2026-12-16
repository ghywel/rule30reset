# Backward decoder search for horizontal-word calendars in a width-w window.
# Row r: bit i = cell x+i. pred(n, c, e): predecessor window given its two eastern cells.
import sys, itertools
def mk(w, word):
    L=len(word); pat=sum(b<<i for i,b in enumerate(word)); m=(1<<L)-1
    def mask(r): return tuple(((r>>i)&m)==pat for i in range(w-L+1))
    def pred(n,c,e):
        p=[0]*(w+2); p[w+1]=e; p[w]=c
        for k in range(w-1,0,-1): p[k]=((n>>k)&1)^(p[k+1]|p[k+2])
        return sum(p[k+1]<<k for k in range(w))
    return mask,pred
def test(w, word, N, kmax):
    mask,pred=mk(w,word)
    R=range(1<<w); M=[mask(r) for r in R]; P=[[pred(r,c&1,c>>1) for c in range(4)] for r in R]
    cls={}
    for r in R: cls.setdefault(N(r),[]).append(r)
    V=set()
    for g in cls.values():
        for r in g:
            for s in g:
                for c in range(4):
                    for d in range(4):
                        x,y=P[r][c],P[s][d]
                        if M[x]==M[y] and N(x)!=N(y): V.add((x,y))
    sizes=[len(V)]
    for j in range(1,kmax):
        V={(P[x][c],P[y][d]) for (x,y) in V for c in range(4) for d in range(4) if M[P[x][c]]==M[P[y][d]]}
        sizes.append(len(V))
        if not V: return j+1, sizes
    return None, sizes
if __name__=="__main__":
    word=[int(ch) for ch in sys.argv[1]]; kmax=int(sys.argv[2])
    for w in range(len(word)+2, int(sys.argv[3])+1):
        best=None
        # norms: bits 0..w-2 plus f(last three bits) for every Boolean f
        for f in range(256):
            hi=lambda r: (r>>(w-3))&7
            N=lambda r,f=f: (r & ((1<<(w-1))-1)) | (((f>>hi(r))&1)<<(w-1))
            k,s=test(w,word,N,kmax)
            if k and (best is None or k<best[0]): best=(k,f,s)
        print(w, "best", best, flush=True)

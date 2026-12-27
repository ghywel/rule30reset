# periodic solution built westward from its eastern end; the greedy front walks east through it
import sys,math,random
def west(E1,E2,p,n):
    # returns diagonals [d_0..d_{n}] with d_{n-1}=E1,d_n=E2 (ints, bit f = phase f)
    M=(1<<p)-1; L=[E2,E1]
    for _ in range(n-1):
        c,b=L[-2],L[-1]   # c=d_{j+2}, b=d_{j+1}
        Sc=(c>>1)|((c&1)<<(p-1))  # c(f+1)
        L.append((Sc^(b|c))&M)
    return L[::-1]
def nxt(w,f,p):
    # ticks to first black at or after phase f, or None
    if w==0: return None
    r=((w>>f)|(w<<(p-f)))&((1<<p)-1)
    return (r&-r).bit_length()-1
def greedy(D,p,start,phase):
    t=phase; out=[]
    for j in range(start,len(D)):
        k=nxt(D[j],t%p,p)
        if k is None: return t-phase,out,True
        out.append(k); t+=k+1
    return t-phase,out,False
def best(D,p,start,phases):
    return max(greedy(D,p,start,f)[0] for f in phases)
if __name__=='__main__':
    for p in [8,16,32,64,128,256,512,1024,2048]:
        n=2*p+1; r=[]
        for name,u in [('d',1),('11',3),('101',5),('half',(1<<(p//2))-1),('two',1|1<<(p//2)),('sq',sum(1<<(i*i) for i in range(int(p**.5)) if i*i<p))]:
            D=west(u,0,p,n)     # d_{n}=0 all white, d_{n-1}=u
            ph=range(p) if p<=256 else random.Random(1).sample(range(p),64)
            T=best(D,p,1,ph); r.append(f'{name} {T/(p*math.log2(p)):.2f}')
        print(p,*r,flush=True)

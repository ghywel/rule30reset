import numpy as np
def rec(b):
    n=1<<b; v=np.arange(1,n,2,dtype=np.int64)
    step=lambda x:((x<<2)^((x<<1)|x))&(n-1)
    s=v
    while True:
        t=np.unique(step(s))
        if len(t)==len(s): return s,step
        s=t
def short(x,lo,b):
    r=np.zeros(x.shape,bool)
    for j in range(lo,b):
        if j+4<=b: r|=((x>>(j+1))&7)==2
        if j+7<=b: r|=((x>>(j+1))&63)==30
    return r
for b in range(4,25):
    s,step=rec(b); out=[]
    for lo in (0,4,8):
        for N in (6,13,20,27):
            c=np.zeros(len(s),int); x=s.copy()
            for t in range(N): c+=~short(x,lo,b); x=step(x)
            out.append(f"{c.max()}/{(2*N+16)//7}")
    print(b,len(s),' '.join(out),flush=True)

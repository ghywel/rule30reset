"""Search the driven model and check that the chosen prefixes really close on the time circle."""
from itertools import product
def strip(first,w):
    n=len(first)
    columns=[[0]*n,first]
    for i in range(2,w+1):
        x,y=columns[-2:]
        if not any(y):break
        j=y.index(1)
        z=[0]*n
        for t in range(j,j+n):
            z[(t+1)%n]=x[t%n]^(y[t%n]|z[t%n])
        assert all(z[(t+1)%n]==x[t]^(y[t]|z[t]) for t in range(n))
        columns.append(z)
    return [''.join(map(str,row)) for row in zip(*columns)]
def dry(x):
    return all(len(s)%3!=1 for s in x.split('0')[:-1])
def examples():
    targets=[(6,1),(7,2),(8,3),(9,3),(16,3),(23,0),(32,0)]
    for h in (1,2,4,8,16):
        for b in product(range(2),repeat=h):
            if b[0]: continue
            x=strip(list(b)+[1-i for i in b],32)
            for w,j in targets.copy():
                if len(x[0])<w+1:continue
                for t in range(h):
                    hits=[x[(t+k)%(2*h)][:w+1] for k in (0,h,j,j+h)]
                    if all(map(dry,hits)):
                        print('w',w,'apart',j,'half-driver',''.join(map(str,b)),'tick',t,'rows',*hits,flush=True)
                        targets.remove((w,j));break
    print('no example among the half-drivers tested for',targets)
if __name__=='__main__':examples()

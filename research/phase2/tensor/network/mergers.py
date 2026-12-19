from itertools import product
def tick(row):
    return (row<<2)^((row<<1)|row)
def seed(n):
    row=1
    for t in range(n+1):
        yield tuple((row>>(j+t))&1 for j in range(t+1))
        row=tick(row)
def shift(x,y):
    b,c=x
    return (y^(b|c),b)
def lifts(w):
    # word contains sites 0...t, then a periodic tail
    u,r=w
    m=len(u)
    def back(z):
        for y in r[::-1]:
            z=shift(z,y)
        return z
    # A pair at the start of a periodic interval must lie in the stable image.
    for initial in product(range(2),repeat=2):
        z=initial
        for k in range(1,5):
            z=back(z)
            if z==initial:break
        else: continue
        a=[]
        for y in (u[1:]+r*k)[::-1]:
            z=shift(z,y)
            a.append(z[0])
        a=tuple(a[::-1])
        # z_j (input), y_{j+1} (output)
        assert (a[m-1],a[m] if len(a)>m else a[m-1])==initial
        yield a[:m-1],a[m-1:]
def view(w,n):
    s,r=w
    return (s+r*(1+n//len(r)))[:n]
def txt(w):
    return ''.join(map(str,w[0]))+'('+''.join(map(str,w[1]))+')'
def ancestors(t,S):
    rows={(S[t],(0,))}
    count=[]
    for i in range(t-1,-1,-1):
        out=set()
        for row in rows:
            for w in lifts(row):
                if w[0][0]!=S[i][0] or S[i][0]==0 and view(w,2)[1]!=view((S[i],(0,)),2)[1]:continue
                n=2*len(w[1])+len(w[0])+1
                a=view(w,n+2)
                assert tuple(a[j-1]^(a[j]|a[j+1]) for j in range(1,n+1))==view(row,n+1)[1:]
                out.add(w)
        rows=out
        count.append(len(rows))
    return sorted(rows),count

def forward(r,t,S):
    # On tick i only sites 0 through i+len(r) need testing.
    # Beyond i the positive half is still periodic.
    a=(1,)+(r*(2*t+2))[:2*t+len(r)]
    for i in range(t):
        if S[i][0]!=a[0] or not a[0] and a[1]!=S[i][1]:
            return False
        a=(S[i+1][0],)+tuple(x^(y|z) for x,y,z in zip(a,a[1:],a[2:]))
    return a==S[t]+(0,)*len(r)

def main():
    S=list(seed(256))
    bases=open("tails.txt").read().splitlines()
    for t in [*range(1,29),48,64,96,128,200,256]:
        words,k=ancestors(t,S)
        assert all(forward(r,t,S) for _,r in words)
        assert all(r!=r[:k]*(len(r)//k) for _,r in words for k in range(1,len(r)))
        if 2<=t<=4:
            # Exhaust the entire period bound from Arrival.mergePeriod.
            n=3*2**(t-2)
            assert {r for r in product(range(2),repeat=n) if forward(r,t,S)}=={
              r*(n//len(r)) for _,r in words}
        if t>=28:
            assert [''.join(map(str,r)) for _,r in words]==bases
        print(t,len(words),max(k),max(len(r) for _,r in words),flush=True)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions must be enabled")
    main()

"""Sharp western radius for opposite wheels starting at the same final pulse.
Use with the R402 readout.py and founders.py modules on PYTHONPATH.
"""
from readout import scan
from founders import F,ref,step,WEST

def before(x,m):
    # Post-reset q block x encoded low-bit first. Reconstruct row at reset.
    # P0=P2=1, so varying P1 has no effect on any reconstructed Pj for j>=2.
    a,b=0,x
    p=[1,0]
    for _ in range(m+1):
        p.append((a&1)^(p[-1]|p[-2]))
        a,b=b,(a>>1)^(a|b)
    return p

def path(a,b,n,possible,back,parity=1):
    if a==b:
        assert not parity
        return a,b
    parity^=(a^b)&1
    for i in (a>>1,(a+n)>>1):
        for j in (b>>1,(b+n)>>1):
            v=i*n+j
            if possible.get(v,0)&(1<<parity) and a*n+b in back(v):
                x,y=path(i,j,n,possible,back,parity)
                return 2*x+(a&1),2*y+(b&1)
    raise AssertionError

def build(q):
    # Require P0=1000..., P1=0 followed by q then zero padding, with genuine
    # periodic continuation for the whole prefix from tick 48.
    a,b=1,q<<1
    x=1<<F
    assert b<1<<48
    for j in range(1,F+1):
        x|=(b&1)<<(F-j)
        a,b=b,((a>>1)|(((ref[0]>>(F-j+1))&1)<<47))^(a|b)
    assert x&1 and x.bit_length()==F+1
    y=x
    for t in range(48):
        assert y>>F&1==int(t==0) and y>>(F-1)&1==(2*q)>>t&1
        y=step(y)
    assert not ((y^ref[0])&WEST)
    return x,y

def solve():
    results={}
    for m in range(1,19):
        n=1<<((m+1)//2)
        possible,back=scan(m,True)
        initial=[before(a,m) for a in range(n)]
        for v,mask in sorted(possible.items()):
            a,b=divmod(v,n)
            if a>=b or not (mask&2): continue
            x,y=initial[a],initial[b]
            if x[m+1:]!=y[m+1:]: continue
            dif=[i for i in range(m+1) if x[i]!=y[i]]
            equal=sum(x)==sum(y)
            for label,ok in [('arbitrary',True),('equal population',equal),
                             ('one flip',len(dif)==1),('swap',equal and len(dif)==2),
                             ('adjacent swap',equal and len(dif)==2 and dif[0]+1==dif[1])]:
                if ok and label not in results:
                    p,q=path(a,b,n,possible,back)
                    r,u=build(p)
                    s,w=build(q)
                    assert u^w==1<<(F+1)
                    assert r^s==sum(1<<(F-j) for j in dif)
                    assert (r.bit_count()==s.bit_count())==equal
                    print(label,m,'differences',dif,'pulses',bin(p^q)[2:][::-1],
                          'q words',p,q,'weights',r.bit_count(),s.bit_count())
                    results[label]=m
    assert list(results.values())==[8,10,11,12,18]

if __name__=='__main__':
    solve()

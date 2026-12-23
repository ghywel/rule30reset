"""Residual cancellation at any separation. East first, input at tick 49167."""
from collections import defaultdict
from bridge import masks, observed, step, equations, changes

def spots(x,s):
    r=bin(x)[2:][::-1]
    i=r.find(s)
    while i>=0:
        yield i+2
        i=r.find(s,i+1)

def resolve(x,y,j,k):
    # Actual input, proposed child, and typed observations of the proposed transition.
    assert (x>>(j-2))&63==13 and (x>>(k-2))&15==0 and abs(k-j)>=6
    u,h=masks(x)
    z=y^(7<<(j+1))^(1<<(k+1))
    hh=h^(1<<j)^(1<<k)
    uu=u^(1<<j)^(1<<(j+3))^(1<<k)^(1<<(k+1))
    equations(x,z,uu,hh)
    assert uu.bit_count()==u.bit_count() and hh.bit_count()==h.bit_count()
    assert observed(x,z)==(uu|hh)
    assert z.bit_count()==y.bit_count()
    def F2(g,a,b):
        # z=2 evaluation of (1+z)Y + L X - (2+z)(P-U) + z H.
        return 3*g+7*x-4*((1<<(x.bit_length()+2))-1-a)+2*b
    assert F2(y,u,h)==0
    assert F2(z,uu,hh)==4*((1<<j)-(1<<k))
    return z

def run():
    x=1
    d=0
    for t in range(49168):
        d+=2*x.bit_count()-(2*t+1)
        assert d
        if t!=49167:x=step(x)
    y=step(x)
    assert y.bit_count()==49086 and step(y).bit_count()==49275
    assert d+2*y.bit_count()-98337==-215
    # Separations >=6 make the two changed child patches and their
    # immediate futures disjoint. One neighbouring bit on each side
    # of an input site can affect a child, hence two per side suffice
    # for the difference in future counts.
    pools=[]
    for pattern,mask in [('101100',7),('0000',1)]:
        groups=defaultdict(list)
        for j in spots(x,pattern):
            w=(y>>(j-1))&127
            key=tuple(changes(w,w^(mask<<2),2))
            groups[key].append(j)
        pools.append(groups)
    a,b=pools
    ds=set()
    count=0
    for sig,js in a.items():
        for k in b[-sig[0],2-sig[1]]:
            for j in js:
                m=abs(k-j)
                if m>=6:
                    ds.add(m)
                    count+=1
    print('ties',count,'distinct separations',len(ds),'largest',max(ds))
    largest=max(ds)
    miss=next(i for i in range(1,largest+2)
              if not any(m in ds for m in range(i,largest+1,i)))
    print('every modulus through',miss-1,'has a multiple among these separations')
    for j,k in ((96821,31285),(98324,33)):
        z=resolve(x,y,j,k)
        assert list(changes(y,z,2))==[0,2]
        assert d+2*z.bit_count()-98337+2*step(z).bit_count()-98339==0
        print('delete',j,'insert',k,'separation',abs(j-k),'D',0)
    # Stronger test. With honest labelling each coefficient cancels.
    # With guessed labels every coefficient lies between -2 and 2.
    from itertools import product
    values=set()
    for a,b,c,v,y,h,g in product(range(2),repeat=7):
        if h and (b or y):continue
        f=c-b-y+2*b*y+a*v-2*h
        values.add(f)
        if v==(b^(a|g)):
            assert (f==0)==(y==(c^(a|b)) and h==a*(1-b)*c)
    assert values==set(range(-2,3))
    print('coefficient range and local decoding checked')

if __name__=='__main__':
    run()

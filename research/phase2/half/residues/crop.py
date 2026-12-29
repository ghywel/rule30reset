"""A finite certificate covering all later dates for the four-site return."""
from return_test import from_west as F, isolated, weights


def witness(x):
    buckets={}
    for j in range(3,min(1298,x.bit_length()+1)):
        w=(x>>(j-3))&31
        if w not in (4,6):
            continue
        for k in buckets.get((w,j%6),[]):
            a=w,j%6,k+j
            b=10-w,j%6,k+j
            if b in buckets:
                return sorted(buckets[b]+[k,j])
            buckets[a]=[k,j]
        buckets.setdefault((w,j%6),[]).append(j)


def check(x,e):
    a,b,c,d=e
    assert a+d==b+c and len({i%6 for i in e})==1
    assert {((x>>(i-3))&31) for i in e}=={4,6}
    y=F(x)
    f=y^sum(1<<i for i in e)
    z=F(y)
    assert not ((y^f)&~(x<<1)) and not ((F(f)^z)&~(f<<1)) and not isolated(x,f)
    A=weights(y,f)
    assert weights(F(f),z)==[(j+2,s) for j,s in A]
    assert sum(s for j,s in A)==sum(j*s for j,s in A)==0


def main():
    mask=(1<<1299)-1
    x=1
    seen={}
    while x not in seen:
        seen[x]=len(seen)
        x=F(x)&mask
    T=seen[x]
    print('1299 western cells repeat from',T,'period',len(seen)-T)
    miss=[]
    for x,t in seen.items():
        e=witness(x)
        if e is None or e[-1]>=1298:
            miss.append(t)
            continue
        check(x,e)
        if t>=T:
            print(t,e)
    print('last no certificate at',max(miss))
    assert max(miss)<T


if __name__=='__main__':
    main()

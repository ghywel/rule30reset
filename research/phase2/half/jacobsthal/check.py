"""Independent bit evolution from each of 319 Jacobsthal founders for 129 rows."""
from math import gcd, isqrt

def J(n):
    return (2**n-(-1)**n)//3

def v2(n):
    assert n>0
    return (n&-n).bit_length()-1

def step(x):
    return x^((2*x)|(4*x))

def wall(x):
    return (x>>1)^(x|(2*x))

def prime(x):
    return x>1 and all(x%i for i in range(2,isqrt(x)+1))

def lead(x):
    return 2*x.bit_count()-x.bit_length()

def main():
    N=320
    labels=[J(k) for k in range(N+1)]
    assert all(labels[k+2]==labels[k+1]+2*labels[k] for k in range(N-1))
    xs=labels[:]
    first={}
    primes=[k for k in range(3,32) if prime(labels[k])]
    split=[]
    print('n, J_n, binary, first even tick white in zero-boundary half')
    for n in range(2,N+1):
        x=labels[n]
        goal=n if n%2==0 else (n+1 if n%4==1 else n+3)
        for t in range(goal+1):
            if t%2==0:assert x%2==int(t<goal)
            x=wall(x)
        if n<=11:print(n,labels[n],bin(labels[n])[2:],goal)
    for t in range(129):
        e=(-1)**t
        a=(xs[2]-e)//4
        b=1+3*e*a
        assert 4*b==1+3*e*xs[2]
        assert a%2==0 and 4*a==xs[2]-e
        if t>=3:
            assert bin(xs[2])[2:7]==('11011' if t%2 else '11001')
        for n in range(2,N+1):
            z=xs[n]
            assert z==(a<<n)+e*labels[n]
            assert 3*e*(-1)**n*z==(-2)**n*b-1
            assert gcd(z,labels[n])==gcd(a,labels[n])
            assert z.bit_length()==n-1+2*t
            assert v2(9*z*z-1)-1==n
            assert lead(z)==lead(xs[2])+e*(n%2)
            if n>=4:assert z==xs[n-1]+2*xs[n-2]
        # Direct check of every available pair, including spacings 1,2.
        for k in range(1,N-1):
            for n in range(2,N+1-k):
                assert gcd(xs[n],xs[n+k])==gcd(xs[n],labels[k])
        # One period of indices, using the spacing identity only to
        # append the final one or two entries where n>N.
        for k in range(3,N+1):
            d=labels[k]
            hits=[n%k for n in range(2,2+k) if (xs[n] if n<=N else (a<<n)+e*J(n))%d==0]
            reduced=[(-r)%k for r in range(k) if (a-e*(-1)**r*labels[r])%d==0]
            assert len(hits)<=1 and hits==reduced
            if k in primes:
                assert bool(hits)==(pow(b,k,d)==1)
            if k==8 and t==2:
                assert b==19 and pow(b,8,d)==1 and not hits
                split=[(n,gcd(xs[n],xs[n+k])) for n in range(2,2+k)]
                assert split==[(2,5),(3,17),(4,1),(5,1),(6,5),(7,1),(8,1),(9,1)]
            if k==3:assert hits==[(e*xs[2]-1)%3]
            if not t:assert hits==[0]
            elif hits:
                first.setdefault(k,(t,hits[0]))
                assert (t==1 and k==3) or (t==2 and k<=4) or (t==3 and k<=5) or (t>=4 and k<=2*t-2)
        if t in [0,1,2,3]:
            print('tick',t,'rows',xs[2:10],'gcd for index 2 and 7',gcd(xs[2],xs[7]))
        xs=[step(x) for x in xs]
    print('prime test across 129 ticks at gaps',primes)
    print('gap 8 tick 2 pairs (index, gcd)',split)
    print('first positive tick and index modulo k through tick 128',sorted(first.items()))
    assert first[3]==(1,1) and first[4]==(2,2) and first[5]==(3,1)
    assert first[7]==(11,2) and first[11]==(92,2)
    assert gcd(step(3),step(171))==gcd(13,853)==1
    assert 59*3033169==J(29)
    assert gcd(step(5),step(J(10)))==3
    assert prime(43) and step(43)==213==3*71 and not prime(171) and step(171)==853 and prime(853)
    for k in [3,4,5,7,11]:
        t,n=first[k]
        if n<2:n+=k
        u,v=J(n),J(n+k)
        for _ in range(t):u,v=step(u),step(v)
        assert gcd(u,v)==J(k)
        print('k',k,'t',t,'indices',n,n+k,'rows',u,v,'gcd',gcd(u,v))
    print('All identities, leads and width exclusions checked.')
if __name__=='__main__':main()

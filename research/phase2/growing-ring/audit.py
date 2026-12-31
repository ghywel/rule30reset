"""Direct simulation, with no dependencies. Bit strings are written west to east."""
from itertools import product


def ring(x, b=1, east=True):
    u=x+[b] if east else [b]+x
    return [u[i-1]^(v|u[(i+1)%len(u)]) for i,v in enumerate(u)]


def ordinary(x):
    return [a^(b|c) for a,b,c in zip(x,x[1:],x[2:])]


def value(x):
    a=0
    for b in x:
        a=b-2*a
    return a


def correction(x):
    return sum((-2)**(len(x)-1-i) for i in range(len(x)-2) if x[i:i+3]==[1,0,1])


def inv(z):
    out=[]
    for v in z:
        out.append(v^int(any(out[-2:])))
    return out


def test(seed,T):
    # A(t) is cut from a row with a fixed checkerboard at x<0
    # and a black point immediately after the initial word.
    a=list(seed)
    p=[i%2 for i in range(-T,0)]+a+[1]+[0]*(2*T+1)
    w=[0,1]+a
    for t in range(T+1):
        assert p[T-t:T-t+len(a)+1]==a+[1]
        if t:assert p[T-t-1]==1 or t==T
        assert w==[0,1]+a
        a=ring(a)
        w=ring(w,1)
        p=ordinary(p)


def periods(n):
    # Determine least periods using a common dyadic period and direct comparison.
    a=[1]
    b=[1]
    ans=[]
    for j in range(n):
        seed=1 if j==0 else j%2
        z=[seed]
        for i in range(2*max(len(a),len(b))):
            z.append(z[-1]^(b[i%len(b)]|a[i%len(a)]))
        assert z.pop()==seed
        a,b=b,z
        p=len(b)
        while p>1 and b[:p//2]==b[p//2:p]:p//=2
        ans.append(p)
        b=b[:max(p,len(a))]
        assert p>=2
        if j>=1: assert all(b[t%len(b)]==(t-j)%2 for t in range(j))
    return ans


if __name__=='__main__':
    for n in range(1,10):
        for word in product(range(2), repeat=n):test(word,25)
    print('ordinary wedge and prefix padding, all 1022 nonempty starts of width <=9, ticks 0..25')
    a=w=b=[1]
    zs=[]
    for t in range(1025):
        if t:assert w==[1]+a[:-1] and a[-2]==a[-1]
        if t in range(0,61,10):
            m=next((i for i,x in enumerate(a) if x!=i%2),len(a))
            print('east',t,'prefix',m,'normalized error',format(value(a)/(-2)**t+2/3,'.10g'))
        na=ring(a)
        nb=ring(b,1,False)
        if t:
            assert value(na)==3*value(a)-2*correction(a)+(1-2*(1-a[0])*a[1])*(-2)**(t+1)-1
            assert -2*value(nb)==3*value(b)-2*correction(b)+(2*b[-1]-2*(1-b[0])*b[1]-1)*(-2)**(t+1)+(b[-1]-2)+4*b[-2]*(1-b[-1])
        zs.append(2*value(a)-1)
        a,w,b=na,ring(w,0),nb
    for h in [8,16,24,32,48,64,128]:
        r=(h&-h).bit_length()-1
        misses=[]
        for t in range(len(zs)-h):
            e=zs[t+h]-3**h*zs[t]
            if (e&-e)!=2**(r+2):misses.append(t)
        print('first_miss exceptions',h,misses)
    print('periods',periods(29))
    r=[1,1]+[i%2 for i in range(1,100)]
    for t in range(1,16):
        r=inv(r)
        i=max(j for j,b in enumerate(r) if b!=(j+1+t)%2)
        print('back',t,i,''.join(map(str,r[:i+2])))

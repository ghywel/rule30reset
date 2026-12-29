"""Compare all four event types and both empty tags against the original trajectory."""
from pathlib import Path
import random


def child(x):
    w=b'\0\0'+x+b'\0\0'
    return bytes(a^(b|c) for a,b,c in zip(w,w[1:],w[2:]))


def compare(x,y,u,v,m,d):
    # Subtract counts directly at sites where a neighbourhood or child differs.
    X=b'\0\0'+x+b'\0\0'
    U=b'\0\0'+u+b'\0\0'
    totals={}
    for j in range(len(y)):
        if X[j:j+3]==U[j:j+3] and y[j]==v[j]:
            continue
        for sign,p,q in ((-1,X,y),(1,U,v)):
            a,b,c=p[j:j+3]
            if not b:
                assert q[j]==a^c
            tags=[('empty','born','died','lived')[2*b+q[j]]]
            if not b and a==c:
                tags.append('101' if a else '000')
            for name in tags:
                for k in range(d+1):
                    key=name,j%m,k
                    totals[key]=totals.get(key,0)+sign*j**k
    return not any(totals.values())


def trial(x,indices,m=6,d=1):
    y=child(x)
    v=bytearray(y)
    for i in indices:
        v[i+5]^=1
    assert not compare(x,y,x,v[:indices[0]+5]+bytes([y[indices[0]+5]])+v[indices[0]+6:],m,d)
    u=x
    for step in range(3):
        if step:
            v=child(u) if step==1 else y
        assert compare(x,y,u,v,m,d)
        assert all(not (u[i] and u[i+1] and v[i+1] and v[i+2]) for i in range(len(u)-1))
        x,u=y,bytes(v)
        y=child(y)
    assert x==u


if __name__=='__main__':
    sites=[list(map(int,s.split()[1:])) for s in Path(__file__).with_name('sites.txt').read_text().splitlines()]
    x=1
    for _ in range(44481):
        x=x^(2*x|4*x)
    for t in range(44481,44497):
        trial(bytes(map(int,bin(x)[2:])),sites[t%16])
        x=x^(2*x|4*x)
    print('all 16 phases, all four events plus both tags, compared with the true history')
    rng=random.Random(493)
    for t in range(512):
        m=rng.choice([1,2,3,5,6,10,12])
        d=rng.randrange(5)
        L=m*rng.randint(12,16)
        js=[7+L*i for i in range(2**(d+1))]
        x=bytearray(rng.getrandbits(1) for _ in range(js[-1]+19))
        for i,j in enumerate(js):
            x[j:j+9]=bytes([0,1,1,i.bit_count()%2,1,0,0,0,0])
        trial(bytes(x),js,m,d)
    print('512 deterministic random backgrounds, orders 0 through 4, seven moduli')
    print('every control with one missing edit failed')

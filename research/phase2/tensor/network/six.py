"""A short-window control and a long-chain check. No SAT or external packages."""
from network import all_rows, check, bits, data, shortest, test
from random import Random
from itertools import product

def alternate(seed,v,m=9):
    # Outer bound. A genuine ambiguity must also be possible from v-m.
    a=max(0,v-m)
    centre=lambda t:seed[t]>>t&1
    east=lambda t:seed[t]>>(t+1)&1
    if centre(v):return False
    for row in product([0,1],repeat=v-a+1):
        for t in range(a,v):
            c=centre(t)
            if c==0 and row[0]!=east(t):break
            row=(c,)+row
            row=tuple(l^(b|r) for l,b,r in zip(row,row[1:],row[2:]))
        else:
            if row[0]!=east(v):return True
    return False

def literal(R,d,p):
    mask=(1<<(d+1))-1
    for vals in product([0,1],repeat=1<<d):
        out={}
        for t,x in R:
            b=vals[min(x,x^mask)]^(x>>d)
            if out.setdefault(t%p,b)!=b:break
        else: return False
    return True

def main():
    if not __debug__:raise RuntimeError('assertions must be enabled')
    seed=all_rows(8192)
    hits,base=check(seed)
    dates=[7,17,43,68,76,21]
    assert all(v in hits for v in dates)
    for t in dates:
        print(t,t%5,format(bits(seed,t,7),'08b'),*hits[t])
    maybe={v for v in range(7,77) if alternate(seed,v)}
    lower={v for v in hits if 7<=v<=76}
    assert set(dates)<=lower<=maybe
    for s in (set(dates),lower,maybe):
        path=shortest(data(seed,s,6),6,5)
        assert len(path)==3
    # An explicit depth-seven observer with exactly one dispensable white exception.
    special={107,105,84,106,85,37,83,42,75,82}
    def F(x):return (x>>7)^(min(x,255-x) in special)
    assert all(F(x)!=F(255-x) for x in range(256))
    errors=[t for t in range(7,77) if (seed[t]>>t)&1==0 and
            F(bits(seed,t,7))!=(t%5 in (0,4))]
    assert errors==[36] and not alternate(seed,36,4) and alternate(seed,36,3)
    whites=data(seed,[t for t in range(7,77) if not seed[t]>>t&1],7)
    special.remove(75)
    assert [t for t,x in whites if F(x)!=(t%5 in (0,4))]==[25]
    assert alternate(seed,25,3) and not alternate(seed,25,4)
    assert all(alternate(seed,t,3) for t in (10,25,36,31,43,68))
    assert all(alternate(seed,t,6) for t in (61,68))
    assert not test(data(seed,maybe,7),7,5)
    print('both one-date repairs checked at 25 and 36')
    print('possible at nine ticks',sorted(maybe))
    print('depth six minimum',len(path),'pairs, depth seven exceptions',errors)
    extra={75,85,150,165,166,169,170,171,211,213,214}
    assert all(((x>>8)^(min(x,511-x) in extra))==(t%5 in (0,4))
               for t,x in data(seed,[t for t,x in whites],8))
    assert [bits(seed,t,8) for t in (25,36)]==[150,151]
    print('depth eight keeps all',len(whites),'white reports')
    # This long path is shortest among the retained witnesses only.
    long=shortest(data(seed,hits,7),7,877)
    assert len(long)==13
    print('depth seven, period 877, retained evidence only',long)
    rng=Random(30)
    for _ in range(500):
        d=rng.randrange(1,4);p=rng.randrange(1,10)
        R=[(t,rng.randrange(1<<(d+1))) for t in rng.sample(range(200),rng.randrange(1,25))]
        assert test(R,d,p)==bool(shortest(R,d,p))==literal(R,d,p)
    print('500 cross-checks passed')

if __name__=='__main__':
    main()

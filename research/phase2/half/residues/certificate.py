"""Independent verification of the genuine seed three-step splice.
No imports from the searches. Use the FULL orbit with the EAST edge in bit 0.
Only input: 16 lines of four WEST-to-east offsets, labelled by t modulo 16.
"""
from pathlib import Path


def F(x):
    return x ^ (2*x | 4*x)


def window(x,w):
    return x >> (x.bit_length()-w)


def verify(t,x,sites):
    assert x.bit_length()==2*t+1
    y=F(x)
    ids=[2*t-3-j for j in sites]
    u=y^sum(1<<i for i in ids)
    v=F(u)
    w=F(F(y))
    assert y!=u and v!=F(y)
    signs=[]
    for j in sites:
        pattern=(x>>(2*t-j-8))&511
        assert pattern in (int('011010000',2),int('011110000',2))
        signs.append(1 if pattern==int('011110000',2) else -1)
    assert all(b-a>=12 for a,b in zip(sites,sites[1:]))
    assert signs[0]==signs[3]==-signs[1]==-signs[2]
    assert len(set(j%6 for j in sites))==1 and sites[0]+sites[3]==sites[1]+sites[2]
    for h,(a,b) in enumerate([(x,u),(u,v),(v,w)]):
        honest=F(a)
        assert a.bit_length()+2==b.bit_length()
        assert (honest^b)&~(a<<1)==0
        survive=(a<<1)&b
        assert not (survive&(survive>>1))
        err={}
        mask=honest^b
        while mask:
            lo=mask&-mask
            err[lo.bit_length()-1]=1 if lo&b else -1
            mask-=lo
        if h==0:
            assert err==dict(zip(ids,signs))
        elif h==1:
            assert err=={}
        else:
            assert err=={i+k:s*c for i,s in zip(ids,signs) for k,c in [(0,-1),(2,1)]}
        for r in range(6):
            for d in (0,1):
                assert sum(i**d*e for i,e in err.items() if i%6==r)==0
    return ''.join('+' if s==1 else '-' for s in signs)


def main():
    rows=[list(map(int,line.split())) for line in Path(__file__).with_name('sites.txt').read_text().splitlines()]
    assert [x[0] for x in rows]==list(range(16))
    width=max(max(x[1:]) for x in rows)+9
    x=1
    prev=[None]*16
    for t in range(100000):
        if 2*t+1>=width:
            v=window(x,width)
            if v==prev[t%16]:
                break
            prev[t%16]=v
        x=F(x)
    else:
        raise AssertionError('no cycle')
    T=t-16
    print('prefix width',width,'equals itself at',T,'and',t)
    print('t r signs west offsets')
    for k in range(t,t+16):
        r=k%16
        assert window(x,width)==prev[r]
        sites=rows[r][1:]
        print(k,r,verify(k,x,sites),*sites)
        x=F(x)
    print('3-step return with 4, 0, 8 edits for every seed date >=',T)


if __name__=='__main__':
    main()

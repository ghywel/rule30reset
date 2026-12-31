"""Exact integer model for append-black. Python integers use no fixed width."""
from itertools import product
from audit import ring, ordinary

def encode(a):
    u = 0
    for i, bit in enumerate(a):
        u = 2*u+(bit^(i&1))
    return 3*u+1+len(a)%2

def unpack(e):
    u, c = divmod(e, 3)
    if e <= 0 or not c:
        raise ValueError('expected a positive integer not divisible by three')
    return u, c

def canonical(e):
    u, c = unpack(e)
    n = u.bit_length()
    n += (n-c+1)%2
    return [(i&1)^((u>>(n-1-i))&1) for i in range(n)]

def tick(e):
    u, c = unpack(e)
    # Odd bit positions are set in the background if c=2, even if c=1.
    even = ((1 << (2*((u.bit_length()+1)//2)))-1)//3
    cb = even << (c-1)
    mask = (u^(u>>1)) & ~(u^cb)
    return 3*(u^(mask<<2))+(3-c)

def untick(e):
    v, out = unpack(e)
    c = 3-out
    u = v & 3
    for j in range(2,v.bit_length()+5):
        equal_white = ((u>>(j-2))&3) == (1 if (j+c)%2 else 2)
        u |= (((v>>j)&1)^equal_white)<<j
    assert tick(3*u+c) == e
    return 3*u+c

def reduce_tail(e):
    u, c = unpack(e)
    if not u:
        return e, 0
    diff = u^(u>>1)
    k = (diff&-diff).bit_length()-1
    return 3*(u>>k)+(3-c if k%2 else c), k

def prefix(a):
    i=0
    while a[i:i+2]==[0,1]:
        i+=2
    return a[i:]

def raw_seam(a):
    return [i%2 for i in range(-8,0)] + a + [a[-1]^(i%2) for i in range(1,18)]

def step_pair(d, left):
    # ECA table bit 4*l+2*c+r. Entries 210 and 180 are used independently.
    return [((180 if (left+i+1)%2 else 210) >> (4*l+2*c+r))&1
            for i,(l,c,r) in enumerate(zip(d,d[1:],d[2:]))]

if __name__=='__main__':
    starts=0
    for n in range(1,15):
        for a in product((0,1),repeat=n):
            a = list(a)
            starts+=1
            e=encode(a)
            assert canonical(e)==prefix(a)
            assert tick(e)==encode(ring(a))
            assert untick(tick(e))==tick(untick(e))==e
            r,k=reduce_tail(e)
            assert (tick(r),k)==reduce_tail(tick(e))
            if e>2:assert r//3%4 in (1,2)
            p=raw_seam(a)
            d=[x^(i%2) for i,x in enumerate(p)]
            for t in range(4):
                assert a==p[8-t:8-t+len(a)]
                assert [v^((i+t)%2) for i,v in enumerate(p)]==d
                p=ordinary(p)
                d=step_pair(d,t-8)
                a=ring(a)
    print('all',starts,'nonempty starts through width 14, both inverses, both phases, canonical reduction, direct ECA numbers')
    print('seed errors')
    e=5
    for t in range(13):
        print(t,e,e//3,''.join(map(str,canonical(e))))
        e=tick(e)

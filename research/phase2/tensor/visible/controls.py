"""Three Rule 30 controls. Python 3, no dependencies. Do not use -O."""

def right(x, c):
    # Bit 0 is +1. The ordinary Rule 30 update driven from the centre.
    return ((x << 1) | c) ^ (x | x >> 1)


def steer(x, n, target):
    # Work backwards from a prescribed prefix on sites +1,...,+n.
    # Outside that triangle, any driver gives identical values.
    undriven = [x]
    for _ in range(n):
        undriven.append(right(undriven[-1], 0))
    controls = []
    for r in reversed(range(n)):
        row = undriven[r] >> r
        for j in reversed(range(r + 1)):
            west = ((target >> j) & 1) ^ int(bool(row & 3))
            row = (row << 1) | west
        controls.append(row & 1)
        target = row >> 1
    return controls[::-1]


def with_pair(stages):
    x = 0
    c, hits = [], []
    p = 1
    for k in range(1, stages+1):
        p *= k
        for bit in (0,1):
            t = ((3*(len(c)+2)+p-1)//p)*p
            m = t//3
            u = t-2*m-1
            assert u > len(c) and t % p == 0
            while len(c) < u:
                c.append(1)
                x = right(x, 1)
            for b in steer(x, m+1, bit << m):
                c.append(b)
                x = right(x, b)
            assert len(c)==t-m and x & ((1<<(m+1))-1)==(bit << m)
            for _ in range(m+2):
                c.append(0)
                x = right(x, 0)
            hits.append((p,t,m,bit))
    return c,hits


def without_pair(horizon):
    c,x = [1],1
    k = 1
    while len(c)<horizon:
        for _ in range(k):
            c.append(0)
            x = right(x,0)
        if not x & 6:
            c.append(0)
            x = right(x,0)
        assert x&6 and x&1
        c.extend([1,1])
        x = right(right(x,1),1)
        k+=1
    return c


def four():
    # Extend the 21-site prefix by all 16 possible relevant blocks.
    seen = {0}
    todo = [0]
    while todo:
        s = todo.pop()
        for tail in range(16):
            x = s | (tail<<21)
            x = right(right(x,1),1)
            assert not x&1
            x = right(x,0)
            assert x&1
            y = right(x,0) & ((1<<21)-1)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen)


def tick(x):
    return (x << 1) ^ (x | x >> 1)


def actual(c):
    # Reconstruct a single initial west from the desired centre and empty east.
    h = len(c)-1
    y, east = 0, 0
    for i,b in enumerate(c):
        east |= (y&1)<<i
        y = right(y,b)
    centre = sum(b<<i for i,b in enumerate(c))
    x = c[0]<<h
    for j in range(h):
        east, centre = centre, (centre>>1) ^ (centre|east)
        x |= (centre&1)<<(h-j-1)
    # Independently evolve a complete ordinary finite row without driving.
    # Omitted western sites cannot affect the tested cone.
    rows = [x]
    for _ in range(h):
        rows.append(tick(rows[-1]))
    assert [r>>h & 1 for r in rows]==c
    return rows


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    c,hits = with_pair(3)
    rows = actual(c)
    h = len(rows)-1
    for p,t,m,b in hits:
        assert rows[t]>>(h+1)&1 == b
        assert not c[t] and not c[t+1]
        assert all((rows[t-j+1]>>(h-j)&1)==b for j in range(1,m+2))
        alt = rows[t-m] ^ (1<<(h+m+1))
        for i in range(t-m,t+1):
            assert (alt>>h)&1==c[i]
            alt=tick(alt)
        assert (alt>>h)&1!=c[t+1]
        print("modulus, date, memory, bit",p,t,m,b)
    c = without_pair(h)
    rows = actual(c)
    h = len(rows)-1
    assert all(b or ((r>>(h+1))&1) for b,r in zip(c,rows))
    print("white dates with E=1",c.count(0),"of",c.count(0))
    c=[1,1,0,0]*512
    rows = actual(c)
    h = len(rows)-1
    assert all(b or (r>>(h+1)&1)==(i%4==3) for i,(b,r) in enumerate(zip(c,rows)))
    print("period four, reachable 21-cell prefixes",four())


if __name__=="__main__":
    main()

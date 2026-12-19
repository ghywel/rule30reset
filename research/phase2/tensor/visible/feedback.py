"""Adaptive eastern control in Rule 30. Python 3, exact integer certificate."""
from math import log2

def transitions(width):
    """Two free right boundary choices. Bit 0 = site +1."""
    m = 1 << width
    def tick(a, c, b):
        return (((a << 1) | c) ^ (a | (a >> 1) | (b << (width-1)))) % m
    return [[{tick(a,c,0),tick(a,c,1)} for a in range(m)] for c in range(2)]

def simulation(T):
    """R[a] comprises states that can copy every response of a."""
    letters = range(len(T[0]))
    R = [set(letters[i%2::2]) for i in letters]
    while True:
        new = [{b for b in R[a] if
                all(R[s].intersection(U[b]) for U in T for s in U[a])}
               for a in letters]
        if new == R:
            return R
        R = new

def graph(width, prune=True):
    T = transitions(width)
    letters = range(len(T[0]))
    R = simulation(T) if prune else [{i} for i in letters]
    # Quotient mutual simulation. Each stored subset then uses maximal elements.
    rep = [min(b for b in R[a] if a in R[b]) for a in letters]
    reps = set(rep)
    down = {b:~sum(1 << a for a in reps if a != b and b in R[a]) for b in reps}
    def reduce(bits):
        result = bits
        while bits:
            bit = bits & -bits
            result &= down[bit.bit_length()-1]
            bits -= bit
        return result
    U,V = [[sum(1 << a for a in {rep[s] for s in S}) for S in table]
           for table in T]
    start = reduce(sum(1 << a for a in reps))
    sets = [start]
    index = {start:0}
    cache = {0:-1}  # zero set always has weight zero at index -1
    def intern(raw):
        if raw not in cache:
            bits = reduce(raw)
            assert bits
            if bits not in index:
                index[bits] = len(sets)
                sets.append(bits)
            cache[raw] = index[bits]
        return cache[raw]
    edges = []
    for S in sets:
        children = [0,0,0]
        while S:
            bit = S & -S
            a = bit.bit_length()-1
            children[a&1] |= U[a]
            children[2] |= V[a]
            S -= bit
        edges.append(tuple(intern(x) for x in children))
    return edges

def extend(G,v):
    return [max(v[a]+v[b],v[c]) for a,b,c in G] + [0]

def control():
    # Compare packed updates to a scalar update on every input at width 8.
    for c,U in enumerate(transitions(8)):
        for a,images in enumerate(U):
            def scalar(b):
                s = [c]+[(a>>i)&1 for i in range(8)]+[b]
                return sum((s[i]^(s[i+1]|s[i+2])) << i for i in range(8))
            assert images == {scalar(0),scalar(1)}
    # Repeat the same finite optimization with no simulation or bitsets.
    # Each node chooses the current C before learning Y on this tick.
    from functools import lru_cache
    for d in range(1,6):
        T = transitions(d)
        @lru_cache(None)
        def exact(S,n):
            if not S or not n:
                return int(bool(S))
            def drive(c):
                return sum(exact(frozenset(b for a in S if (c | (a&1)) == y
                                          for b in T[c][a]),n-1) for y in range(2))
            return max(drive(0),drive(1))
        start = frozenset(range(1<<d))
        for prune in [False,True]:
            G = graph(d,prune)
            v = [1]*len(G)+[0]
            for n in range(1,21):
                v = extend(G,v)
                assert v[0] == exact(start,n)
        exact.cache_clear()
    print("Scalar updates, direct recursion and both subset algorithms agree.")

if __name__ == '__main__':
    if not __debug__: raise RuntimeError("Use Python with assertions enabled")
    control()
    G = graph(8)
    assert len(G) == 534644
    w = [1]*len(G)+[0]
    for _ in range(79):
        w = extend(G,w)
    u = extend(G,w)
    assert min(w[:-1]) > 0 and w[0] == max(w)
    assert all(25*b <= 31*a for a,b in zip(w,u))
    assert 31**1000 < (1<<311)*25**1000
    print("states",len(G),"weight interval",min(w[:-1]),w[0])
    print("upper multiplier 31/25, log2 approximation",log2(31/25))
    print("largest observed ratio at iteration 80",max(b/a for a,b in zip(w,u) if a))

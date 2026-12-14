"""Independent finite checks for W1 prefix clocks, W3 registers and W4 births.
Python 3.10+, no dependencies. The formulas do not depend on these limits.
"""
from collections import deque
from functools import reduce
from operator import xor


def ray(f):
    """The Boolean checks are indexed by chronological lists of odd readings."""
    a = [1]
    for bit in f:
        a.extend((bit, 1))
    width = len(a)
    wall = [0] * (width + 1)
    row = [wall, a]
    for d in range(2, width + 1):
        row.append([row[-1][t+1] ^ (row[-1][t] | row[-2][t])
                    for t in range(width+1-d)])
    return [row[width-s][s] for s in range(width+1)]


def parity(H, r):
    """Parity of failures, also parity of passes, for r positive."""
    if r < 1:
        raise ValueError("add at least one free bit")
    return sum(1-v for j, v in enumerate(H) if not (j & (r-1))) % 2


def read_wall(row, t):
    for _ in range(t):
        row = (row >> 1) ^ (row | (row << 1))
    return row & 1


def natural_checks(depth):
    """Construct starts forward on the physical white wall, one fresh bit at a time."""
    rows = [1]
    yield [1]
    for n in range(1, depth+1):
        new, failures = [], []
        for x in rows:
            for v in (0, 1):
                row = x | ((read_wall(x, 2*n-1) ^ v) << (2*n-1))
                need = 1 ^ read_wall(row, 2*n)
                failures.append(need)
                new.append(row | (need << (2*n)))
        rows = new
        yield failures


def check_prefix():
    data = list(natural_checks(16))
    pairs = 0
    for n in range(16):
        P = 1 << (2*n+1).bit_length()
        for f in range(1 << n):
            bits = [(f >> i) & 1 for i in reversed(range(n))]
            H = ray(bits)
            assert H[0] == data[n][f]
            for r in range(1, 17-n):
                count = sum(data[n+r][f << r:(f+1) << r])
                assert count % 2 == parity(H, r)
                pairs += 1
            if n <= 10:
                g = [parity(H, r) for r in range(1, P+1)]
                assert g[-1] == 1 - H[0] and g[:P//2] != g[P//2:]
                assert all(parity(H, r+P) == g[r-1] for r in range(1, P+1))
                lower = P >> (2*n+1).bit_count()
                assert sum(g) >= lower
                if all(bits):
                    assert sum(g) == lower
                if n:
                    tail = ray(bits[1:])
                    assert all(g[(i+2) % P] ^ g[i] == parity(tail, i+3)
                               for i in range(P))
    print("W1 physical prefixes and extension lengths", pairs, "period checks to n=10")
    for n in (0, 1, 2):
        for N in range(4*n+5, 15):
            def good(m):
                size = 1 << (m-n)
                for f in range(1 << n):
                    k = sum(data[m][f*size:(f+1)*size])
                    if (min(k, size-k) << (3*n+9)) < size:
                        return False
                return True
            assert sum(map(good, range(N, N+3))) >= 2
    print("W1 simultaneous two-of-three checks within width 32 passed")


def transition(q, z):
    """Quotient states in chronological order, oldest first."""
    c = [int(a == 2) for a in q] + [z]
    return tuple(2 if c[i+1] ^ (a != 0) else c[i] for i, a in enumerate(q))


def physical(k):
    """Observe the centre and its eastern neighbour in full forward cones."""
    found = set()
    for x in range(1 << (2*k)):
        trace = []
        for i in range(k):
            trace.append((x >> (k-1)) & 3)
            x = (x << 1) ^ (x | (x >> 1))
        found.add(tuple(trace))
    return found


def explore(start):
    queue = deque([start])
    dist = {start: 0}
    while queue:
        q = queue.popleft()
        for z in (0, 1):
            u = transition(q, z)
            if u not in dist:
                dist[u] = dist[q] + 1
                queue.append(u)
    return dist


def check_registers():
    print("k, all triples, physical quotient, distance to white from witness")
    for k in range(1, 13):
        zero = (0,) * k
        trav = explore(zero)
        hard = explore(zero[:-1] + (2,))
        assert hard.keys() == trav.keys() and max(trav.values()) <= 2*k
        assert max(hard.values()) == hard[zero] == 2*k
        if k <= 8:
            words = {tuple(2 if q & 1 else q >> 1 for q in w) for w in physical(k)}
            assert trav.keys() == words
            assert len(physical(k+1)) == 4*len(words)
        print(k, 3**k, len(trav), hard[zero])


def check_births():
    """Canonical R162 list, with the single seed's actual first two switches."""
    base = 1 << 160
    waves = [base >> 1, base << 1]
    def step(x):
        return (x << 1) ^ (x | (x >> 1))
    for h in range(1, 129):
        d = reduce(xor, waves)
        assert d == base ^ step(base)
        new = d & (d >> 1)
        for w in waves:
            new ^= w & (w >> 1)
        if h == 1:
            assert not new
        else:
            assert new & -new == 1 << (160+2-h)
        y = step(base)
        waves = [step(base ^ w) ^ y for w in waves]
        while new:
            waves.append(new & -new)
            new &= new-1
        base = y
    print("Natural pair through 128 ticks, triangular rank witness 127")


if __name__ == "__main__":
    check_prefix()
    check_registers()
    check_births()

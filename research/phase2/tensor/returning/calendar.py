"""Finite tests of the calendar bound. No imported simulation or data file."""
from collections import defaultdict, Counter


def generate(n):
    row = 1 << n
    out = []
    for _ in range(n):
        w, c, e = ((row >> i) & 1 for i in range(n-1, n+2))
        out.append((c, w, c | e))
        row = (row << 1) ^ (row | (row >> 1))
    return out


X = generate(12000)
C = [x[0] for x in X]
stats = Counter()


def first(a, b):
    for k in range(b):
        if X[a+k] != X[b+k]:
            return k
    raise AssertionError((a, b))


def shift(a, b, m):
    k = first(a, b)
    assert k >= m
    d = b-a
    i = m+(k-m) % d
    u = b+(k-i)
    assert (u-a) % d == 0 and u+i < 2*b and m <= i < m+d
    assert C[u] == C[a] and X[u:u+i] == X[a:a+i] and X[u+i] != X[a+i]
    return u, i


def build(pool, h, binary=False, m=0, q=1):
    """Return the family, or an audible pair if the binary test stops."""
    radix = 2 if binary else 4
    s, B = pool[0], pool[-1]
    assert 2*B < len(C)
    assert all(C[t] == C[s] and X[t:t+m] == X[s:s+m] for t in pool)
    initial = m
    path = []
    bound = initial
    for j in range(1, h+1):
        assert len(pool) >= radix**(h-j)+1
        a, b = min(zip(pool, pool[1:]), key=lambda pair: pair[1]-pair[0])
        u, i = shift(a, b, m)
        candidates = sorted(set(pool + [u]))
        while all(X[t+m] == X[a+m] for t in candidates):
            m += 1
        assert m <= i and max(candidates)+m < 2*B
        if binary:
            for t in candidates:
                if C[t+m+1] != C[a+m+1]:
                    assert X[t:t+m] == X[a:a+m]
                    assert X[t+m] != X[a+m] and max(t,a)+m < 2*B
                    return None, (a,t,m)
        groups = defaultdict(list)
        for t in pool:
            groups[X[t+m]].append(t)
        assert len(groups) <= radix
        key = max(groups, key=lambda k: len(groups[k]))
        pool = groups[key]
        other = next(t for t in candidates if X[t+m] != key)
        path.append((other, m))
        bound += (B-s)//radix**(h-j)
        assert m < bound
        m += 1
    path.append((pool[0], None))
    for j, (a, i) in enumerate(path[:-1]):
        for b, _ in path[j+1:]:
            assert s <= min(a, b) and max(a, b)+i < 2*B
            assert (a-s) % q == (b-s) % q == 0
            assert C[a] == C[b] and X[a:a+i] == X[b:b+i] and X[a+i] != X[b+i]
            if binary:
                assert C[a+i] == 0 and C[a+i+1] == C[b+i+1]
                assert all(r != t for r, t in zip(X[a+i][1:], X[b+i][1:]))
    return path, None


example = None
for b in range(1, 513):
    for a in range(b):
        if C[a] != C[b]:
            continue
        for m in range(first(a, b)+1):
            u, i = shift(a, b, m)
            stats['shifts'] += 1
            if u != b:
                stats['moved'] += 1
                if m > 0 and (example is None or u-b > example[-2]-example[1]):
                    example = (a, b, m, first(a, b), u, i)
best = None
for s in range(128):
    for q in range(1, 11):
        candidates = list(range(s, s+513*q, q))
        for h in range(1, 6):
            sample = candidates[:2*4**(h-1)+1]
            colour = Counter(C[x] for x in sample).most_common(1)[0][0]
            build([x for x in sample if C[x] == colour], h, q=q)
            stats['families'] += 1
            for m in range(4):
                sample = [t for t in candidates if C[t] == C[s] and X[t:t+m] == X[s:s+m]]
                if len(sample) <= 2**(h-1):
                    continue
                pool = sample[:2**(h-1)+1]
                path, heard = build(pool, h, True, m, q)
                if heard:
                    stats['audible'] += 1
                else:
                    stats['silent'] += 1
                    if best is None or h > best[0]:
                        best = (h, m, pool, path)
print(dict(stats))
print('a b m k u i', example)
print('silent h, m, pool, path', best)

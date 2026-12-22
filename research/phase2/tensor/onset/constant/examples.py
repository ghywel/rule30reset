"""Independent finite checks of the claims and examples in README.md."""
from itertools import product
from random import Random


def step(w):
    return tuple(a ^ (b | c) for a, b, c in zip(w[-1:] + w[:-1], w, w[1:] + w[:1]))


def least(w):
    return next(i for i in range(1, len(w) + 1) if w == w[i:] + w[:i])


def ring(n):
    # Label all initial words by their eventual cycle. Track *first* entry.
    wave = {tuple(int((i + j) % 5 < 3) for i in range(n)) for j in range(5)} if n % 5 == 0 else set()
    stripe = {tuple((i + j) % 2 for i in range(n)) for j in range(2)} if n % 2 == 0 else set()
    ans = {w: ('wave', 0) for w in wave}
    ans.update({w: ('stripe', 0) for w in stripe})
    ans[(0,) * n] = ('white', 0)
    for w in product(range(2), repeat=n):
        trace = {}
        while w not in ans and w not in trace:
            trace[w] = None
            w = step(w)
        kind, t = ans.get(w, ('other', 0))
        for a in reversed(trace):
            t += 1
            ans[a] = kind, t
    groups = {k: [] for k in ('white', 'stripe', 'wave', 'other')}
    for w, (k, t) in ans.items():
        groups[k].append(t)
        if k == 'stripe':
            assert t == 0
        if k in ('white', 'wave'):
            m = least(w)
            while m % 2 == 0:
                m //= 2
            assert m == (3 if k == 'white' else 5) or (k == 'white' and least(w) == 1)
    def entry(k):
        return max(groups[k], default='-')
    print(n, *(len(a) for a in groups.values()), entry('white'), entry('wave'))
    if n == 12:
        for k in ('white', 'other'):
            w = next(w for w in sorted(ans) if ans[w][0] == k and least(w) == 12)
            print('  example', k, ''.join(map(str, w)))


def inverse(t, east):
    # Read from the rightmost black at t, then to its west.
    w = list(east) + [int(i % 2 == 1) for i in range(6 * t + 12)]
    d = next(i for i in range(1, t + 1) if east[-i])
    w[t:t+d+1] = [0] * d + [1]
    for _ in range(t):
        for i in range(1, len(w)):
            w[i] ^= w[i-1] | (w[i-2] if i >= 2 else 0)
    return 1 + max(i for i, b in enumerate(w) if b != i % 2)


def white_check():
    vals = []
    for t in range(1, 15):
        largest = max(inverse(t, (1,) + tail) for tail in product(range(2), repeat=t-1))
        g = max((d for d in range(2, t+1, 2) if d % 3), default=0)
        assert largest == (4*t + g + 1 if t >= 2 else 1)
        vals.append(largest)
    print('White cutoffs from T=1 through 14:', *vals)


def delays():
    rng = Random(351)
    for _ in range(40):
        w = tuple(int((j+2) % 5 < 3) for j in range(-200, 0)) + (0,1,0,0,0,1)
        w += tuple(rng.randrange(2) for _ in range(200))
        pending = set(range(1, 41))
        for t in range(1, 138):
            v = step(w)
            for m in list(pending):
                i = 200 - m
                if v[i] != int((2+2*t-m) % 5 < 3):
                    assert t == 3*m+17 and w[i] == v[i] == 0
                    pending.remove(m)
                else:
                    assert w[i] or v[i]
            w = v
        assert not pending
    print('40 random extensions of 010001, each checked at distances 1 to 40.')


if __name__ == '__main__':
    print('width white stripe wave other latestWhite latestWave')
    for n in range(1, 15):
        ring(n)
    white_check()
    delays()

"""R428. Centre-pair cuts on a single seed and independent controls."""
from collections import Counter
from math import gcd, prod
from random import Random


def distribution(words, signal, full=False):
    k = len(words[0])
    counts = Counter(tuple(x * b for b in row) for x, row in zip(signal, words))
    assert sum(counts.values()) == len(words)
    if full:
        assert len(counts) == 2**k and len(set(counts.values())) == 1
    classes = Counter()
    for word, n in counts.items():
        classes[tuple(z * word[0] for z in word[1:])] += n
    assert len(classes) == 2**(k - 1) and len(set(classes.values())) == 1
    biases = [sum(w[i] * n for w, n in counts.items()) for i in range(k)]
    assert sum(b*b for b in biases) <= len(words)**2
    return counts


def seed():
    # Bit j is position j-t. No wrap and no truncation of the moving row.
    rows = [1]
    for _ in range(6100):
        a = rows[-1]
        rows.append((a << 2) ^ ((a << 1) | a))

    def bit(t, j):
        return (rows[t] >> j) & 1

    def spin(t, j):
        return 2 * bit(t, j) - 1

    def doubles(j, p):
        return all(not bit(t, j) and bit(t, j+1) != bit(t+p, j+1)
                   for t in range(1500, 2000))

    clocks = [2, 4, 8]
    cuts = [next(j for j in range(1, 1001) if doubles(j, p)) for p in clocks]
    print('Seed (white index, clock)', list(zip(cuts, clocks)))
    assert cuts[:2] == [7, 28]
    first, stop = 4000, 5600
    boundary = {}
    charges = {}
    for j, p in zip(cuts, clocks):
        for t in range(first, stop + 3):
            m, phase = divmod(t - j - 1, 2)
            u = t-m
            r = spin(u, j + 1) * (-1 if phase else 1)
            assert r == spin(u, t-2*m) * spin(u+1, t-2*m+1)
            # Accumulate the XOR of the two OR gates along the ray.
            flag = 0
            for i in range(m):
                a, b = t-1-i, t-1-2*i
                flag ^= bool((rows[a] >> b) & 3) ^ bool((rows[a+1] >> (b+1)) & 3)
            x = spin(t, t) * spin(t+1, t+1)
            assert x == (1 - 2*flag) * r
            boundary[p, t] = r
            charges[p, t] = (x-r)//2
            if t >= first + 2*p:
                assert r == -boundary[p, t-2*p]

    samples = 0
    rng = Random(428)
    for m in range(1, 32):
        active = [p for p in clocks if m % (4*p) != 0]
        if not active:
            continue
        length = 4*max(active)//gcd(m, 4*max(active))
        for a in range(first, first+2*m):
            dates = range(a, a+m*length, m)
            words = [tuple(boundary[p, t] for p in active) for t in dates]
            counts = distribution(words, [spin(t,t)*spin(t+1,t+1) for t in dates])
            distribution(words, [rng.choice((-1, 1)) for _ in dates])
            distribution(words, [(-1)**(a % m)] * length, full=True)
            if m == 1 and a == first:
                masks = {''.join(str(int(x < 0)) for x in w): n for w, n in counts.items()}
                print(f'Nonzero net defects, [{a},{a+length}):',
                      [masks.get(f'{i:03b}',0) for i in range(8)])
            samples += 1
    assert samples == 2 * sum(range(1, 32))
    print(samples, 'seed progression windows, each also checked on random and constant signs')
    for lag in (1, 2, 3):
        p = clocks[lag-1]
        for t in range(first, stop):
            x = spin(t,t) * spin(t+lag,t+lag)
            r = prod(boundary[q,t+i] for i, q in enumerate(clocks[:lag]))
            east = sum(charges[q,t+i] * spin(t,t) * spin(t+i,t+i) *
                       prod(boundary[clocks[h], t+h] for h in range(i+1, lag))
                       for i, q in enumerate(clocks[:lag]))
            assert x == r + 2*east
            if t >= first+2*p:
                assert r == -prod(boundary[q,t-2*p+i] for i,q in enumerate(clocks[:lag]))
    print('4800 chained autocorrelation identities at lags 1, 2 and 3')


def harmonic():
    rng = Random(429)
    checks = 0
    for p in (2, 4, 8, 16, 32):
        for _ in range(12):
            v = [rng.choice((-1, 1)) for _ in range(p)]
            v += [-x for x in v]
            for d in range(1, 4*p+1):
                if d % (2*p) == 0:
                    continue
                h = p//gcd(d,p)
                for a in range(2*p):
                    cycle = [v[(a+i*d) % (2*p)] for i in range(2*h)]
                    assert all(cycle[i+h] == -cycle[i] for i in range(h))
                    total = lo = hi = 0
                    for value in cycle:
                        total += value
                        hi, lo = max(hi, total), min(lo, total)
                    assert total == 0 and hi-lo <= h
                    checks += 1
    print(checks, 'stride-dependent harmonic bounds')


if __name__ == '__main__':
    seed()
    harmonic()

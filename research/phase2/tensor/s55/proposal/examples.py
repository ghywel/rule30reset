"""Independent finite checks of calendar arithmetic, with dates counted from zero."""
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def prefix(w, start, n):
    return ''.join(w[i % len(w)] for i in range(start, start+n))


def misses(x, refs, width):
    return [i for i in range(len(x)-width+1)
            if all(x[i:i+width] != prefix(f, i, width) for f in refs)]


def joins(refs, d, w):
    hits = {}
    for i, f in enumerate(refs):
        for j, g in enumerate(refs):
            if prefix(f, w-d+1, len(f)) != g and prefix(f, w-d+1, d-1) == g[:d-1]:
                hits[i, j] = prefix(f, 0, w-d+1) + prefix(g, 0, w)
    return hits


def main():
    small = rotations('100')
    assert misses('100101001', small, 5) == [1, 2, 3]
    refs = rotations('1001001000000000101000000000') + ['0'*28]
    assert len({f[:14] for f in refs}) == 29 > len({f[:13] for f in refs})
    pairs = joins(refs, 14, 28)
    assert set(pairs) == {(18, 17), (2, 5)}
    for pair, x in pairs.items():
        assert misses(x, refs, 28) == list(range(1, 15))
        assert [i for i in range(15) if x[i] != x[i+28]] == [0, 1, 4, 10, 13, 14]
        print('local phases', *pair, x)
    # Vary p, d and w independently. Two calendars suffice to test the full
    # mask. These families need not contain every rotation.
    count = 0
    for p in range(1, 6):
        for f, g in combinations(map(''.join, product('01', repeat=p)), 2):
            d = min(d for d in range(1, p+1)
                    if all(prefix(f, a, d) != prefix(g, a, d) for a in range(p)))
            for w in range(p, p+4):
                for b in range(p):
                    if prefix(f, b, d-1) != prefix(g, b, d-1):
                        continue
                    u = (b-(w-d+1)) % p + p
                    v = u+w-d+1
                    y = prefix(f, 0, u+w) + prefix(g, u+w, 2*w)
                    assert misses(y, (f, g), w) == list(range(u+1, v))
                    slips = [i for i in range(len(y)-p) if y[i] != y[i+p]]
                    assert slips == [i for i in range(u+w-p, v) if f[i % p] != g[i % p]]
                    assert (slips[0], slips[-1]) == (u+w-p, v-1)
                    count += 1
    print(count, 'absolute-clock joins passed, including widths equal to the period')


if __name__ == '__main__':
    main()

"""Recount the windows directly, including both sharpness constructions."""
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def fits(word, p):
    return word[p:] == word[:-p]


def least(word):
    return next(p for p in range(1, len(word)+1) if fits(word, p))


def trace(n):
    row = 1
    xs = []
    for t in range(n):
        xs.append(2 if row >> t & 1 else row >> (t+1) & 1)
        row = (row << 2) ^ ((row << 1) | row)
    return xs


def run(x, s, q, length, w):
    return all(least(x[i:i+w]) > q for i in range(s, s+length))


def main():
    xs = trace(256)
    assert least(xs[:5]) == 3 and all(fits(xs[i:i+4], 3) for i in (0, 1))
    assert xs[12:19] == [1, 2, 0, 2, 2, 0, 1] and least(xs[13:19]) > 3
    assert fits(xs[13:18], 3) and run(xs[:19], 12, 3, 2, 6)
    assert all(not run(xs, s, 3, 2, 5) for s in (12, 13))
    print('22022 forces both bounds from genesis, 1202201 forces width six by start 13')
    for name, x in [('joint', xs), ('centre', [int(i == 2) for i in xs])]:
        print(name, ''.join(map(str, x[54:64])), [least(x[i:i+5]) for i in range(54, 60)])
    good = [s for s in range(15) if run(xs, s, 28, 14, 68)]
    assert good
    print('Q=28 L=14 starts through 14', good)
    count = 0
    for q in range(2, 5):
        for length in range(1, 5):
            w = 2*q-2+length
            for n in range(w, 14):
                for x in product((0, 1), repeat=n):
                    # B=n-1, a=0. Slicing clips the later windows at B.
                    if least(x[length-1:]) > q:
                        assert any(run(x, s, q, length, w) for s in range(n-w+1))
                        count += 1
    print(count, 'binary tests meeting the premise through 13 letters')
    for q in range(2, 21):
        for length in range(1, 21):
            w = 2*q-2+length
            c = length+q-1
            x = [int((i-c) % (q if i < c else q-1) == 0) for i in range(4*w)]
            assert least(x[length-1:w+1]) > q
            assert not any(run(x, s, q, length, w-1) for s in range(2*w))
            y = [0]*(2*w) + [1]
            assert least(y[length-1:]) > q
            assert next(s for s in range(w+2) if run(y, s, q, length, w)) == w+1
    print('380 width and deadline examples passed')


if __name__ == '__main__':
    main()

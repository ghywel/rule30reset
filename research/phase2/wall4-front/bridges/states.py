"""Test whether the complete parity clock retains the physical continuation."""
from itertools import product
from operator import xor
from functools import reduce
from check import ray, read_wall


def state(word):
    """Each letter is (H,H OR K) on adjacent diagonals, indexed from time 0."""
    col = [1]
    for v in word:
        col.extend((v, 1))
    T = len(col) - 1
    rows = [[0] * (T+2), col]
    while len(rows[-1]) > 1:
        a, b = rows[-1], rows[-2]
        rows.append([a[i+1] ^ (a[i] | b[i]) for i in range(len(a)-1)])
    H = tuple(rows[T+1-i][i] for i in range(T+2))
    Q = tuple(h | rows[T-i][i] for i, h in enumerate(H[:-1]))
    return H, Q


def backwards(terminal, driver):
    vals = [terminal]
    for v in reversed(driver):
        vals.append(vals[-1] ^ v)
    return tuple(reversed(vals)) + (0,)


def advance(st, b):
    H, Q = st
    J = backwards(b, Q)
    first = tuple(u | v for u, v in zip(H, J))
    new = backwards(1, first)
    return new, tuple(u | v for u, v in zip(new, J))


def companion(H, new):
    """Recover Q from H and H for the extension by one white reading."""
    q = [0] * (len(H)-1)
    carry = 0
    for i in range(len(q)-1, -1, -1):
        q[i] = 1 if H[i] else new[i] ^ new[i+1] ^ carry
        carry ^= q[i]
    return tuple(q)


def follow(st, bound):
    for age in range(bound):
        H, Q = st
        if H[0]:
            return age
        st = advance(st, reduce(xor, Q))
    return bound


def verify():
    first, split = None, None
    print('n, distinct clocks, clock pairs, passing starts')
    for n in range(13):
        starts = set()
        clocks = {}
        past = {}
        passed = 0
        for w in product((0, 1), repeat=n):
            H, Q = st = state(w)
            starts.add(st)
            a = advance(st, 0)
            assert a == state(w + (0,))
            assert advance(st, 1) == state(w + (1,))
            assert companion(H, a[0]) == Q
            if H in clocks and clocks[H][0] != Q and first is None:
                first = clocks[H][1], w
            clocks[H] = Q, w
            if not H[0]:
                passed += 1
                x = sum(ray(w[:i])[0] << (2*i) for i in range(n))
                # Even depths are recovered from the odd wall readings.
                for i, bit in enumerate(w):
                    x |= (bit ^ read_wall(x, 2*i+1)) << (2*i+1)
                length = next((j for j in range(8) if not read_wall(x, 2*(n+j))), 8)
                assert follow(st, 8) == length
                if H in past and past[H][0] != length and split is None:
                    split = past[H], (length, w)
                past[H] = length, w
        print(n, len(clocks), len(starts), passed)
    print("First unequal continuations", first)
    print("First different physical lifetimes (capped at 8)", split)


if __name__ == "__main__":
    verify()

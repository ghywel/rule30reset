"""The half breath of E30's conveyor with a white added cell: d(N) = the number of states it loses, and the proof of
d(N+3) = d(N+2) + 2 d(N) for every N >= 2.

An image fixes the whole state once site 0 is guessed, so it has 0, 1 or 2 predecessors, and d(N) is the number of pairs of different
states with one image. Two copies are run from right to left. What matters of them is (s[k], s[k+1], s'[k], s'[k+1]), 16 states, so
d(N) = sum of u A^(N-2) w with a fixed 16 x 16 matrix A. Then d(N+3) - d(N+2) - 2 d(N) obeys the recurrence of order 16 of A, and
16 zeros in a row make it zero for ever."""
from itertools import product
B = (0, 1)

def count(N):
    total = 0
    for g, h in product(B, repeat=2):                  # the guesses for site 0 of the two copies
        vec = {}
        for a, b in product(B, repeat=2):              # site N-1 of the two copies; site N is white
            if a ^ (0 | g) == b ^ (0 | h): vec[a, 0, b, 0] = vec.get((a, 0, b, 0), 0) + 1
        for _ in range(N - 1):                         # sites N-2, ..., 0
            new = {}
            for (a, a1, b, b1), m in vec.items():
                for l, r in product(B, repeat=2):
                    if l ^ (a | a1) == r ^ (b | b1): new[l, a, r, b] = new.get((l, a, r, b), 0) + m
            vec = new
        total += sum(m for (a, _, b, _), m in vec.items() if (a, b) == (g, h) and g != h)
    return total // 2

def direct(N):
    ring = lambda s, n: [s[i - 1] ^ (s[i] | s[(i + 1) % n]) for i in range(n)]
    return 2 ** N - len({tuple(ring(list(s) + [0], N + 1)[1:]) for s in product(B, repeat=N)})

d = {N: count(N) for N in range(2, 61)}
assert all(d[N] == direct(N) for N in range(2, 13))
assert all(d[N + 3] == d[N + 2] + 2 * d[N] for N in range(2, 58))
print('d(2), d(3), ... =', *[d[N] for N in range(2, 16)])
print('ok   d(N) from the rule alone for N = 2 ... 12, and 56 zeros in a row')

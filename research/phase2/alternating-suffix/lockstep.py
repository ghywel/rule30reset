# K138: one forward step from a kit-locked front (Rule30CheckerboardLock.Lock).
# x on [L-W, L+14], L even, checkerboard cb(i) = (i odd) left of L, differences 1101101aa1 at L..L+9,
# then five free cells. Is y = rule30(x) locked at L+4 (checkerboard left of L+4 on the window)?
def rule(l, c, r): return l ^ (c | r)
def cb(i): return i % 2          # L = 0
W = 12
res = {}
for a in (0, 1):
    diffs = [1,1,0,1,1,0,1,a,a,1]
    base = {i: cb(i) for i in range(-W, 0)}
    for k, d in enumerate(diffs): base[k] = d ^ cb(k)
    for e in range(32):
        x = dict(base)
        for k in range(5): x[10 + k] = (e >> k) & 1
        y = {i: rule(x[i-1], x[i], x[i+1]) for i in range(-W + 1, 14)}
        left_ok = all(y[i] == cb(i) for i in range(-W + 1, 4))
        locks = [ap for ap in (0, 1) if all((y[4 + k] ^ cb(4 + k)) == d for k, d in enumerate([1,1,0,1,1,0,1,ap,ap,1]))]
        if left_ok and locks:
            res.setdefault(a, []).append((e, locks[0]))
for a in (0, 1):
    print("a =", a, "continuations:", len(res.get(a, [])), "next letters:", [ap for _, ap in res.get(a, [])],
          "cells L+10..L+14:", [format(e, '05b')[::-1] for e, _ in res.get(a, [])])

# Independent control for lockstreak.cpp: evolve every assignment of x_t(B+2..B+5k) beside a stripe
# ending black at B = 0 with x_t(1) = 1, and read the black end of the stripe's maximal alternating
# block directly each tick. Count assignments whose black end advances by exactly 4 at each of k ticks.
def black_end(row, start):
    p = start
    while row.get(p + 1, 0) != row.get(p, 0):
        p += 1
    return p if row.get(p, 0) == 1 else p - 1
def count_streaks(k):
    n = 5 * k - 1
    total = 0
    for e in range(1 << n):
        row = {i: (1 if (-i) % 2 == 0 else 0) for i in range(-6 * k - 12, 1)}   # stripe, black at 0
        row[1] = 1
        for q in range(n): row[2 + q] = (e >> q) & 1
        b, ok = 0, True
        lo, hi = -6 * k - 12, 2 + n + 2
        for j in range(k):
            row = {i: rule(row.get(i - 1, 0), row.get(i, 0), row.get(i + 1, 0)) for i in range(lo + 1, hi)}
            lo, hi = lo + 1, hi - 1
            nb = black_end(row, -4 * k - 4 + j + 1)   # inside the stripe, well west of the end
            if nb - b != 4: ok = False; break
            b = nb
        total += ok
    return total
for k in (1, 2, 3, 4):
    print("brute force, k =", k, "streaks:", count_streaks(k))

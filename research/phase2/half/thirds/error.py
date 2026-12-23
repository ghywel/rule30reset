"""Conditional sign intervals from wide.cpp. Python 3.10+, run with assertions."""
import sys
from collections import deque
from math import isqrt

# Height A and actual settled width W are from ancestry/measurement.csv.
A, D, W = 658610176, -793658449502, 498492408
B, L = 65536, 64
P, Q, K = 75685, 100000, 8
J = 2107985255
assert A % L == 0


def ceil(a, b):
    return -(-a // b)


def radius(t):
    return 128 + K * (isqrt(t - 1) + 1)


def slices(filename, limit):
    assert limit >= B and limit % B == 0
    prev, I0 = 0, 0
    with open(filename) as f:
        assert f.readline().strip() == "w,M,I,low,high"
        for row in f:
            if prev >= limit:
                break
            w, M, I, lo, hi = map(int, row.split(','))
            assert w == prev + B and lo <= M <= hi
            assert lo * B <= I - I0 <= hi * B
            if prev < W <= w:
                assert lo <= 2 * 2184 <= hi
            yield w, lo, hi, I0, I
            prev, I0 = w, I
    assert prev == limit


def model(n, records):
    """Outward integer bounds on the R375 model, using its original 0.757."""
    z = n * 757 // 1000
    for w, lo, hi, I0, I in records:
        if w >= z:
            r = w - z
            assert 0 <= r < B
            a = max(I0 + (B-r)*lo, I-r*hi)
            b = min(I0 + (B-r)*hi, I-r*lo)
            assert a <= b
            return a * 1000 // (64*757), ceil(b * 1000, 64*757)
    return None


def track(filename, limit, broad):
    # For each class print consecutive blocks with one common guaranteed sign.
    # Inflation 24 per row covers 64-tick intervals, 13 covers 32.
    modes = ((20, 64), (60, 64), (60, 0), (60, 32))
    runs = {m: [] for m in modes}
    snapshots = [1760, 2560, 4000, 8000, 12000, 16000, 24000, 32000,
                 40000, 64000, 80000, 128000, 160000, 256000, 320000]
    want = deque(m * 1000000 for m in snapshots)
    points = []
    low, high = deque(), deque()
    w = 0
    rows = slices(filename, limit)
    t, x, y = A, D, D
    while True:
        # t through u-64 have nominal widths in the same length-B bin.
        i = (P*t // Q) // B
        u = L * ceil((i+1)*B*Q, L*P)
        if broad:
            left = max(W, 75*t // 100)
            right = ceil(76*(u-L), 100)
        else:
            left = max(W, P*t // Q - radius(t))
            right = P*(u-L) // Q + radius(u-L)
        assert t < u and left <= right and right <= 2*t + 1
        while w < right:
            rec = next(rows, None)
            if rec is None:
                break
            w, lo, hi, _, _ = rec
            while low and low[-1][1] >= lo:
                low.pop()
            while high and high[-1][1] <= hi:
                high.pop()
            low.append((w, lo))
            high.append((w, hi))
        if w < right:
            break
        while low[0][0] < left:
            low.popleft()
        while high[0][0] < left:
            high.popleft()
        lo, hi = low[0][1], high[0][1]
        blocks = (u-t)//L
        xx, yy = x + blocks*lo, y + blocks*hi
        assert xx <= yy
        for m, r in runs.items():
            inflation = 0 if m[1] == 0 else (13 if m[1] == 32 and right <= J else 24)
            e = m[0] + inflation
            sign = ('black' if x > e*t and xx > e*u else
                    'white' if y < -e*t and yy < -e*u else 'open')
            if not r or r[-1][0] != sign:
                r.append((sign, t))
        while want and want[0] <= u:
            n = want.popleft()
            assert t <= n and n%L == 0
            h = (n-t)//L
            points.append((n, x + h*lo, y + h*hi))
        t, x, y = u, xx, yy
    assert t > A
    print("through width", w, "last full group at height", t)
    print("height, D(A)+west_low, D(A)+west_high, R375_low, R375_high")
    # A second iterator is used so the putative model can be read at its
    # own, generally different, width. The checks use no floating point.
    r = slices(filename, limit)
    for n, a, b in points:
        result = model(n, r)
        print(n, a, b, *(result if result else ['-', '-']))
    for m, r in runs.items():
        print('tolerance', m[0], {0: 'multiples of 64', 64: 'all heights via blocks of 64',
              32: 'all heights via blocks of 32 then 64'}[m[1]])
        for j, (sign, h) in enumerate(r):
            print(sign, h, r[j+1][1] if j+1 < len(r) else t)


if __name__ == '__main__':
    assert __debug__
    assert len(sys.argv) == 3 or (len(sys.argv) == 4 and sys.argv[3] == '--broad')
    track(sys.argv[1], int(sys.argv[2]), len(sys.argv) == 4)

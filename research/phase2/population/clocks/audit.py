import runpy
from collections import Counter
from pathlib import Path
from random import Random

clocks = runpy.run_path(str(Path(__file__).with_name("jump.py")))
Record = clocks["Record"]
if not __debug__:
    raise SystemExit("Run without -O")
rng = Random(331)
C = Counter()


def test(row, h):
    r = Record.from_row(row)
    L = r.L
    off = max(abs(j) for j in row) + L + 2 * h + 10
    z = sum(1 << (off + j) for j in row)

    def bit(k):
        return (z >> (k + off)) & 1

    def nxt(z):
        return (z << 1) ^ (z | (z >> 1))

    dd = 0
    for t in range(L):
        assert bit(0) == r.black
        if not r.black:
            dd += bit(1)
        if r.mode == -1:
            u = v = (L - t) % 2
        if r.mode == 0:
            u, v = 1, 0
        if r.mode == 1:
            u = v = 0
        if r.mode == 2:
            u, v = 1 - (L - t) % 2, int(t < L - 1)
        if r.mode == 3:
            u = v = 1 - (L - t) % 2
        assert (bit(t - L), bit(t - L + 1)) == (u, v), (r, row, t)
        z = nxt(z)
    assert bit(0) != r.black
    assert dd == r.d
    left = sum(bit(-i - 1) << i for i in range(h))
    right = sum(bit(i + 1) << i for i in range(h))
    assert left == r.left(row, h)
    assert right == r.right(row, h)
    po = 0
    q = None
    for i in range(h):
        z = nxt(z)
        b = bit(0)
        if b == r.black and q is None:
            q = i + 1
        po |= b << i
    assert r.following(row, h) == q
    assert r.post(row, h) == po
    assert r.one(row) == po & 1
    C[r.mode] += 1


for i in range(1, 2**16):
    test({k - 8 for k in range(16) if (i >> k) & 1}, 6)
for h in range(1, 8):
    for L in [2 ** (h + 1) + i for i in [-1, 0, 1, 2]]:
        for a in range(10):
            westtail = {-k for k in range(L + 1, L + h + 1) if rng.randrange(2)}
            easttail = {k for k in range(L + 1, L + h + 1) if rng.randrange(2)}
            test(westtail | easttail | {-L}, h)
            test(westtail | easttail | {L}, h)
            test(
                westtail
                | easttail
                | set(range(0, -L, -2))
                | ({-L} if L % 2 else set()),
                h,
            )
            for gap in [L - 2, L - 3, L - 4]:
                if gap < 1:
                    continue
                test(westtail | easttail | {gap, -gap}, h)
for h in range(1, 41):
    for L in [7 * ((h + 3) // 4) + j for j in [1, 2, 3]]:
        for _ in range(15):
            start = set(range(0, -L, -2)) | ({-L} if L % 2 else set())
            left = {-k for k in range(L + 1, L + h + 1) if rng.randrange(2)}
            right = {k for k in range(1, L + h + 1) if rng.randrange(2)}
            test(start | left | right, h)
print(C, sum(C.values()))

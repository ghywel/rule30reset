"""First returns to every centre lead, with the genesis included."""
import hashlib
from pathlib import Path
import sys
import numpy as np

if not __debug__:
    raise SystemExit("enable assertions")
data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == "5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604"
c, w, e, lf = (np.frombuffer(data, dtype="i1").reshape(-1, 4) - 48).T
assert np.all(lf == -38) and all(np.all((0 <= x) & (x <= 1)) for x in (c, w, e))
assert np.array_equal(c[1:], w[:-1] ^ (c[:-1] | e[:-1]))
d = np.r_[np.int32(0), (2*c - 1).cumsum(dtype=np.int32)]

def longest_pair_run(x, zero):
    # A chain of k pairs has k+1 equal endpoint readings, two ticks apart.
    # An interruption on either side ends the chain. Allow either starting parity.
    best = (0, 0)
    for i in (0, 1):
        y = x[i::2]
        splits = np.r_[-1, np.flatnonzero(y[1:] != y[:-1]), len(y)-1]
        lengths = np.diff(splits) - 1
        if zero:
            lengths[y[splits[:-1]+1] != 0] = -1
        j = lengths.argmax()
        best = max(best, (int(lengths[j]), -int(i+2*(splits[j]+1))))
    k, a = best[0], -best[1]
    assert np.all(x[a:a+2*k+1:2] == x[a])
    print("pairs", "zero" if zero else "any ", k, "start", a, "lead", x[a],
          "word", "".join(map(str, c[a:a+2*k])))

def describe(x, a, b, side):
    interior = x[a+1:b]
    h = int(x[a])
    assert h == x[b] and (side*(interior - h)).min() > 0
    assert 2*int(c[a:b].sum()) == b-a
    print("above" if side > 0 else "below", a, b, "lead", h, "length", b-a,
          "each", (b-a)//2, "min/max inside", interior.min(), interior.max())

for n in (1000000, len(c)):
    x = d[:n+1]
    hits = np.flatnonzero(x[1:] == 0)+1
    middle = hits[hits < n]
    crossings = np.count_nonzero(x[middle-1] != x[middle+1])
    print("N", n, "lead", x[-1], "range", x.min(), x.max(),
          "ties", len(hits), "last", hits[-1], "crossings", crossings)
    for zero in (True, False):
        longest_pair_run(x, zero)
    last = {}
    best = {}
    for b, v in enumerate(map(int, x)):
        a = last.get(v)
        last[v] = b
        if a is None:
            continue
        side = 1 if c[a] else -1
        if b-a > best.get(side, (0,))[0]:
            best[side] = (b-a, a, b)
    for side in (1, -1):
        _, a, b = best[side]
        describe(x, a, b, side)

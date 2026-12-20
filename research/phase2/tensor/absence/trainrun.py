"""Longest stretch of the orbit's column 1 that follows the repeating train 1001101000."""
import sys
from hashlib import sha256
from pathlib import Path
import numpy as np

b = Path(sys.argv[1]).read_bytes()
assert sha256(b).hexdigest() == "5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604"
e = np.frombuffer(b[2::4], dtype=np.uint8) - 48
n = len(e)
train = np.array([1,0,0,1,1,0,1,0,0,0], dtype=np.uint8)

def longest(mask):
    # longest run of True and where it starts
    m = np.concatenate(([0], mask.astype(np.int8), [0]))
    d = np.diff(m)
    s, f = np.flatnonzero(d == 1), np.flatnonzero(d == -1)
    if len(s) == 0:
        return 0, -1
    k = np.argmax(f - s)
    return int(f[k] - s[k]), int(s[k])

best = (0, -1, -1)
for phase in range(10):
    pattern = np.resize(np.roll(train, -phase), n)
    L, at = longest(e == pattern)
    best = max(best, (L, at, phase))
print("ticks", n, "longest train-following stretch", best[0], "from tick", best[1])
L, at = longest(e[10:] == e[:-10])
print("longest stretch with column 1 equal to itself 10 ticks earlier", L, "ending near", at + L + 10)

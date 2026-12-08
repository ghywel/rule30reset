# Development probe. Two copies of the east half of Rule 30 (sites 1, 2, ...),
# both fed the same fair driver column c at site 0, with independent fair starts.
# Reports how often the two copies disagree at site 1 at tick t.
import numpy as np, sys
T = int(sys.argv[1]); S = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
rng = np.random.default_rng(seed)
W = T + 2
dis = np.zeros(T + 1, dtype=np.int64)
dis2 = np.zeros(T + 1, dtype=np.int64)   # disagreement at site 2
for s in range(S):
    c = rng.integers(0, 2, size=T + 1, dtype=np.uint8)
    A = rng.integers(0, 2, size=(2, W), dtype=np.uint8)   # two copies, sites 1..W
    for t in range(T + 1):
        w = W - t                                           # valid cells at tick t
        dis[t] += A[0, 0] ^ A[1, 0]
        dis2[t] += A[0, 1] ^ A[1, 1]
        if w < 3: break
        left = np.empty((2, w - 1), dtype=np.uint8)
        left[:, 0] = c[t]; left[:, 1:] = A[:, :w - 2]
        A[:, :w - 1] = left ^ (A[:, :w - 1] | A[:, 1:w])
ts = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]
print("T", T, "samples", S)
for t in ts:
    if t <= T:
        lo, hi = max(0, t - t // 4), min(T, t + t // 4)
        n = (hi - lo + 1) * S
        print(t, "site1 %.4f" % (dis[lo:hi + 1].sum() / n), "site2 %.4f" % (dis2[lo:hi + 1].sum() / n), "window", lo, hi)

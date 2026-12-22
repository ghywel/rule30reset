"""Independent check of the minimal forbidden windows with numpy: every east row of the
window's length at once, as an array of bits.  A window is forbidden if no row meets the
demands; minimal if both one-tick shortenings are met by some row."""
import numpy as np, random, sys
def feasible(w):
    L = len(w)
    if L == 0: return True
    n = 1 << L
    idx = np.arange(n, dtype=np.uint32)
    row = [((idx >> k) & 1).astype(np.uint8) for k in range(L)]   # site k+1
    ok = np.ones(n, dtype=bool)
    for t, s in enumerate(w):
        c = 1 if s == 'B' else 0
        if s == 'a': ok &= row[0] == 1
        if s == 'b': ok &= row[0] == 0
        width = len(row)
        new = []
        for k in range(width - 1):
            left = np.uint8(c) if k == 0 else row[k - 1]
            new.append(left ^ (row[k] | row[k + 1]))
        row = new
    return bool(ok.any())
words = open(sys.argv[1]).read().split()
random.seed(1)
full = [w for w in words if len(w) <= 16]
sample = [w for w in words if len(w) > 16]
sample = random.sample(sample, min(400, len(sample)))
bad = 0
for w in full + sample:
    if feasible(w) or not feasible(w[1:]) or not feasible(w[:-1]):
        bad += 1; print('DISAGREE', w)
print('checked', len(full), 'windows of length <= 16 and', len(sample), 'sampled of length 17-22; disagreements', bad)

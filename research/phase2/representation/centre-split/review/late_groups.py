"""claudeM5 (M288): how late can a complete four-row group sit on the seed? (COMPUTED, illustration only)
Group at depth d: a matching age v and ages s, t, u departing from v's first d+5 western bits at
d, d+2 and d+4 (SeedBudget.no_alternation). For each d report the group with the largest minimum age
among ages 0..N-1, and how many v admit a group with all four ages >= N/2.
Run: python3 -I late_groups.py > out.json  (about 2 minutes; numpy needed).
Also: of the 98 forcing words of length 15, how many occur on the seed before 65,536.
"""
import json, sys, time
import numpy as np
T0 = time.time()
N = 1 << 20
WB = 26
off = N + 2
r = 1 << off
west = np.zeros(N, dtype=np.uint32)
cen = np.zeros(N + 40, dtype=np.uint8)
mask = (1 << WB) - 1
for t in range(N + 40):
    if t < N:
        w = (r >> (off - WB)) & mask          # bit k of w is site k - WB, so site -(j+1) is bit WB-1-j
        west[t] = int(format(w, '0%db' % WB)[::-1], 2)   # bit j is depth j, site -(j+1)
    cen[t] = (r >> off) & 1
    r = (r << 1) ^ (r | (r >> 1))
    if t % 131072 == 0:
        print('row', t, round(time.time() - T0, 1), file=sys.stderr)

# sanity: compare with a direct small simulation
W = 60
row = [0] * (2 * W + 1); row[W] = 1
for t in range(50):
    for j in range(min(WB, W - 1)):
        assert (int(west[t]) >> j) & 1 == row[W - j - 1], (t, j)
    assert cen[t] == row[W]
    row = [row[i - 1] ^ (row[i] | row[i + 1]) if 0 < i < 2 * W else 0 for i in range(2 * W + 1)]

out = {}
ages = np.arange(N, dtype=np.int64)
for d in range(14, 21):
    lat = {}
    for k in (d, d + 2, d + 4):
        keys = (west & np.uint32((1 << (k + 1)) - 1)).astype(np.int64)
        latest = {}
        # latest age for each (k+1)-bit prefix
        order = np.argsort(keys, kind='stable')
        ks = keys[order]; ag = ages[order]
        last = np.r_[ks[1:] != ks[:-1], True]
        for kk, aa in zip(ks[last].tolist(), ag[last].tolist()):
            latest[kk] = aa
        lat[k] = latest
    best = (-1, None)
    late_count = 0
    for v in range(N):
        wv = int(west[v])
        cand = [v]
        ok = True
        for k in (d, d + 2, d + 4):
            want = (wv ^ (1 << k)) & ((1 << (k + 1)) - 1)
            a = lat[k].get(want)
            if a is None:
                ok = False; break
            cand.append(a)
        if not ok:
            continue
        m = min(cand)
        if m >= N // 2:
            late_count += 1
        if m > best[0]:
            best = (m, cand)
    out[d] = dict(max_min_age=best[0], group_v_s_t_u=best[1], matching_v_with_all_ages_ge_half=late_count)
    print('d', d, out[d], round(time.time() - T0, 1), file=sys.stderr)

# forcing words of length 15 that occur on the seed before 65,536
def forcing_words(d):
    lanes = 1 << (d + 1)
    full = (1 << lanes) - 1
    def ln(k):
        bits = ((np.arange(lanes, dtype=np.uint32) >> k) & 1).astype(np.uint8)
        return int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little')
    cl = [ln(k) for k in range(d + 1)]
    res = []
    for w in range(1 << d):
        row = [full if (w >> (d - 1 - i)) & 1 else 0 for i in range(d)] + cl
        for _ in range(d):
            row = [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(row) - 1)]
        v, = row
        if v in (0, full):
            res.append(w)
    return res
fw = forcing_words(15)
seen = set((west[:65536] & np.uint32((1 << 15) - 1)).tolist())
out['forcing15'] = dict(words=len(fw), occurring_before_65536=sum(w in seen for w in fw))
print('seconds', round(time.time() - T0, 1), file=sys.stderr)
print(json.dumps(out, indent=1))

"""claudeM5: check the largest pairwise silent visit set found by authority.cpp before 2^20.

usage: python3 -I silent.py SEED20.cols
Reads starts in the order C(0), C(1), W(0), C(2), W(1), ... and asserts that every pair of the
four listed starts first differs at a west step, after a common joint word of 13 ticks.
"""
import sys

cols = open(sys.argv[1]).read().split()
C = [int(c[0]) for c in cols]
W = [int(c[1]) for c in cols]


def bits(s, d=64):
    out = [C[s]]
    for j in range(d):
        out += [C[s + j + 1], W[s + j]]
    return out


S = [116570, 277987, 260570, 404546]
firsts = []
for a in range(4):
    for b in range(a + 1, 4):
        x, y = bits(S[a]), bits(S[b])
        p = next(i for i in range(len(x)) if x[i] != y[i])
        assert p >= 2 and p % 2 == 0, (S[a], S[b], p)
        firsts.append(p)
assert min(firsts) == 26
print('four starts, six pairs, every first difference at a west step; common word of 13 ticks')

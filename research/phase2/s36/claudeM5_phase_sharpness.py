# claudeM5, S36 carrying read: under a normalized alternating centre, at which relative phases can a fall start at
# depth d, over every golden white-tick window? A single phase at depths 1..8 is what the five-symbol test uses;
# both phases at depth 9 and beyond mean no window argument at one site forbids a phase there.
import itertools
n = 10; Dmax = 2 * n - 3
words = [w for w in itertools.product((0, 1), repeat=n) if all(w[i] or w[i + 1] for i in range(n - 1))]
def rows(s):
    U = 2 * n
    R = [[u % 2 == 0 for u in range(U)], [True if u % 2 == 0 else bool(s[u // 2]) for u in range(U)]]
    for d in range(2, Dmax + 1):
        a, b = R[d - 1], R[d - 2]
        R.append([a[u + 1] ^ (a[u] or b[u]) for u in range(len(a) - 1)])
    return R
can = {d: set() for d in range(1, Dmax + 1)}
for w in words:
    r = rows(w)
    for d in range(1, Dmax + 1):
        for p in (0, 1):
            if r[d][p] and not r[d][p + 1]: can[d].add(p)
print('golden words of', n, 'symbols:', len(words))
print('phases at which a fall can start, by depth:', ' '.join('%d:%s' % (d, ''.join(map(str, sorted(can[d])))) for d in can))

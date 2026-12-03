"""claudeCloud_posthoc.py: two checks made AFTER the K117 runs (not registered; ledger K118 reports them as such).
(1) The exact law of the west's own lifetime Q for a fair random west half and a fair random centre colour, by
    enumerating every 18-cell west window: Q <= 15 depends on the nearest 17 cells only.  Compared with the seed's
    histogram from gate-results.json.
(2) The control words whose height ratio left the registered band: their opening bits."""
import json, random, sys
from fractions import Fraction
def west_life(y, c, cap=15):
    prev = None
    for s in range(cap + 1):
        w = y & 1
        if c:
            if not w: return s
        else:
            d = 1 - w
            if d and prev: return s
            prev = d
        y = (y >> 1) ^ (y | (y << 1) | c)
        c ^= 1
    return cap + 1
BITS = 18
counts = [0] * 17
for c in (0, 1):
    for y in range(1 << BITS):
        counts[west_life(y, c)] += 1
total = 2 << BITS
law = [Fraction(n, total) for n in counts]
seed = json.load(open(sys.argv[1]))
qh = seed['Q_hist']; N = sum(qh)
print("Q | exact fair law | as a decimal | seed share | seed count | expected | (obs-exp)/sqrt(exp)")
chi = 0.0
for q in range(13):
    exp = float(law[q]) * N; z = (qh[q] - exp) / exp ** 0.5; chi += z * z
    print(q, law[q], "%.6f" % float(law[q]), "%.6f" % (qh[q] / N), qh[q], "%.1f" % exp, "%+.2f" % z)
print("chi-square over Q = 0..12: %.2f on 13 cells; onsets %d" % (chi, N))
rnd = random.Random(20261203)
words = {}
for k in range(8): words['random%d' % k] = [rnd.getrandbits(1) for _ in range(96)]
for name in ('random2', 'random6', 'random7'):
    print(name, "first 48 bits:", ''.join(map(str, words[name][:48])))

# (3) The flip at +2: the seed plus a black cell at +2 differs from the seed only at t+2 (even t) and at
#     t, t+1, t+2 (odd t).  Induction: diagonal t-1 of the seed is white at even ticks.  Checked to tick 4000.
def run(blacks, T):
    row = set(blacks); rows = []
    for t in range(T):
        rows.append(row)
        lo, hi = min(row) - 1, max(row) + 1
        row = {j for j in range(lo, hi + 1) if ((j - 1 in row) ^ ((j in row) or (j + 1 in row)))}
    return rows
A = run({0}, 4000); B = run({0, 2}, 4000)
ok = all((A[t] ^ B[t]) == ({t + 2} if t % 2 == 0 else {t, t + 1, t + 2}) for t in range(4000))
inner = all(((t - 1) in A[t]) == (t % 2 == 1) for t in range(1, 4000))
print("flip at +2: damage is {t+2} at even t and {t, t+1, t+2} at odd t, for every t < 4000:", ok)
print("the seed's cell at t-1 is white at even t and black at odd t, t < 4000:", inner)

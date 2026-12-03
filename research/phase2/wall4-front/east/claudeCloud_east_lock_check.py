"""claudeCloud, K120, after the runs (not registered): where does a far flip stop in a lock?

Fair random easts beside a centre that alternates (white onset) run S0 = 1,000 white ticks.  Easts whose kicks in the
last 300 white ticks have the ether lock's period 2, the seven-lock's gaps 5, 2, 5, 2, ..., or neither rhythm nor the
trap's gaps 3 and 5, get one cell flipped at site L and both copies run 6L + 600 more white ticks.  Reported: how many
flips change a kick, the least site the difference reaches, and whether the unflipped east keeps its rhythm to the end.
Independent of the frozen C program claudeCloud_east_hear.c: Python integers and another random generator.

usage: python3 claudeCloud_east_lock_check.py EASTS [L]      (the note uses 60000 32; about a minute)
"""
import random, sys, collections
S0, L, N = 1000, int(sys.argv[2]) if len(sys.argv) > 2 else 32, int(sys.argv[1])
S1 = 6 * L + 600
WIDTH = 2 * (S0 + S1) + L + 64
rng = random.Random(2026120305)
def tick(y, c):
    return ((y << 1) | c) ^ (y | (y >> 1))
classes = collections.Counter(); stop = collections.defaultdict(collections.Counter); heard = collections.Counter()
kept = collections.Counter()   # (class, heard, unflipped run keeps its periodic kicks to the end)
for n in range(N):
    y = rng.getrandbits(WIDTH)
    k = []
    for q in range(S0):
        k.append(y & 1); y = tick(y, 0); y = tick(y, 1)
    pos = [j for j in range(S0 - 300, S0) if k[j]]
    gaps = [b - a for a, b in zip(pos, pos[1:])]
    if all(k[j] == k[j + 2] for j in range(S0 - 90, S0 - 2)) and any(k[S0 - 90:]): cls = "ether"
    elif gaps and all(g in (3, 5) for g in gaps): cls = "trap"
    elif gaps and set(gaps) == {2, 5} and all(a != b for a, b in zip(gaps, gaps[1:])): cls = "seven"
    elif gaps and set(gaps) == {5}: cls = "five"
    else: cls = "other"
    classes[cls] += 1
    if cls in ("seven", "ether", "five", "other"):
        y2 = y ^ (1 << (L - 1)); least = L; h = 0; k1 = []
        for q in range(S1):
            if (y & 1) != (y2 & 1): h = 1
            k1.append(y & 1)
            for c in (0, 1):
                y = tick(y, c); y2 = tick(y2, c)
                d = y ^ y2
                if d:
                    s = (d & -d).bit_length()
                    if s < least: least = s
        stop[cls][least] += 1; heard[cls] += h
        per = 7 if cls == 'seven' else 2 if cls == 'ether' else 5 if cls == 'five' else 0
        kk = k[S0 - 300:] + k1
        kept[(cls, h, bool(per) and all(kk[j] == kk[j + per] for j in range(len(kk) - per)))] += 1
print("easts", N, "L", L, dict(classes))
for c in stop: print(c, "heard", heard[c], "least site reached", dict(sorted(stop[c].items())))
for key in sorted(kept): print("class %s, flip heard %d, unflipped run stays periodic %s: %d" % (key + (kept[key],)))

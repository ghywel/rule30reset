"""Post hoc, after the frozen run of damage.py (M282's prediction 5 failed on one flip).

Not a test of a written prediction: it explains the failure and measures what the note quotes.
1. Scan flips across row 800 of the seed: only a flip just inside a white left diagonal, and the
   flip of the edge cell itself, run west at full speed.
2. The seed's left diagonal 399 (counting the left edge as diagonal 0) is white from tick 501 to
   6000; the flip on diagonal 400 at age 800 advances on every one of 5000 ticks, and its damage
   integer changes sign exactly at the black cells of diagonal 398 met on the way (the advance law).
3. The forward-sum remainder exponent of damage.py's runs without that flip.
Run: python3 posthoc.py
"""
import math
import random

from damage import F, val, bit, lg, sgn

seed = [1]
while len(seed) < 801:
    seed.append(F(seed[-1]))
t0 = 800

print('1. flips across row 800 (site = 800 - depth): slope of the leftmost-difference depth, ticks 500-1500')
for k0 in range(700, 1601, 50):
    a, b = seed[t0], seed[t0] ^ (1 << k0)
    K = []
    for t in range(1500):
        a, b = F(a), F(b)
        K.append((a ^ b).bit_length() - 1)
    print(f'   site {800 - k0:5d}: {(K[1499] - K[499]) / 1000:.3f}')

print('2. the ride beside the white diagonal D399')
T = 6000
s, d398, d399 = 1, {}, {}
for t in range(T + 1):
    if 2 * t >= 399:
        d399[t] = bit(s, 2 * t - 399)
    if 2 * t >= 398:
        d398[t] = bit(s, 2 * t - 398)
    s = F(s)
print(f'   D399 black ticks after 500: {sum(v for t, v in d399.items() if t > 500)} (to tick {T})')
a, b = seed[t0], seed[t0] ^ (1 << 1200)
D, advances, agree = val(b) - val(a), 0, 0
for t in range(t0, t0 + 5000):
    K = (a ^ b).bit_length() - 1
    site = t - K                      # the front's site: right edge t minus depth
    dist = site + t                   # distance from the seed's left edge -t
    u = d398[t] if dist == 400 else None
    a, b = F(a), F(b)
    K2 = (a ^ b).bit_length() - 1
    D2 = val(b) - val(a)
    advances += K2 == K + 2
    agree += u is not None and (sgn(D2) != sgn(D)) == bool(u)
    D = D2
print(f'   advances {advances} of 5000; sign changes matching the black cells of D398 on {agree} of 5000 ticks')
print(f'   log2|D| per tick over the ride: {(lg(D) - lg(val(seed[t0] ^ (1 << 1200)) - val(seed[t0]))) / 5000:.4f}')

print('3. forward-sum remainder exponent at N = 1000, damage.py runs without the D399 ride')
worst = -1e9
runs = [(seed[800], k0) for k0 in (400, 800)]
rng = random.Random(30)
runs += [((r := rng.getrandbits(2000) | (1 << 2000)), 1000) for _ in range(20)]
for row, k0 in runs:
    a, b, logs = row, row ^ (1 << k0), []
    for t in range(1500):
        a, b = F(a), F(b)
        logs.append(lg(val(b) - val(a)))
    worst = max(worst, max(logs[t + 999] - 1000 * math.log2(3) - logs[t - 1] for t in range(1, 501, 50)))
print(f'   largest exponent over {len(runs)} runs and 10 starts each: {worst:.1f}')

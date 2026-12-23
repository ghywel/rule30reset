"""Clock time, as distinct from depth. python3 time.py /path/to/bands.bin
All comparisons are descriptive. Controls are neighbours, not independent trials.
"""
import hashlib
import sys
import numpy as np

if not __debug__:
    raise SystemExit('enable assertions')
a = np.memmap(sys.argv[1], '<u4', 'r').reshape(-1, 4)
assert hashlib.sha256(a).hexdigest() == '7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d'
B, cut, west, _ = a.T
assert len(B) == 2**24 and 2*int(B.sum())-len(B)**2 == -3274722294


def score(l, r):
    """Black minus white in [l,r)."""
    assert 0 <= l < r <= len(B)
    return 2*int(B[l:r].sum()) - (r*r - l*l)


def contrast(t, h):
    return score(t, t+h) - score(t-h, t)


def gain(t):
    return int(B[t])-int(B[t-1])


def comparison(t, h):
    # 33 disjoint pairs of adjacent h-tick windows, same phase modulo 32.
    assert h % 32 == 0 and 33*h <= min(t, len(B)-t)
    times = [t + 2*h*i for i in range(-16, 17)]
    changes = [contrast(j, h) for j in times]
    gains = [gain(j) for j in times]
    def rank(values):
        return sum(abs(x) >= abs(values[16]) for x in values)
    before, after = score(t-h, t), score(t, t+h)
    print(t, h, before, after, after-before, rank(changes),
          gain(t), rank(gains), sum(x>0 for x in changes))
    return after-before, rank(changes), gain(t), rank(gains)


# Tiny independent check on arrival of the first four period doublings.
# Low bit is west. Test for first simultaneous return at distances p and 2p
# through depths j-1 and j respectively, with a flip at j after p ticks.
rows = [1]
for _ in range(600):
    x = rows[-1]
    rows.append((x << 2) ^ ((x << 1) | x))
assert all(r.bit_count() == B[i] for i, r in enumerate(rows))
print('Tick 0 is the founder. Gain = B(t) minus B(t-1). Score = total black minus white.')
print('Outside the footprint is white. Wheel 8 settles at t=2 before reaching the footprint at t=4.')
print('Initial clocks. t is first return of prefix [0,j) after p, with flip at j.')
print('depth j, old p, t, gain at t, score [t-p,t), score [t,t+p), score [t+p,t+2p)')
for p, j in [(1,3), (2,8), (4,29), (8,400)]:
    mask = (1 << j) - 1
    t = next(i for i in range(560) if not (rows[i] ^ rows[i+p]) & mask)
    assert all((rows[i] ^ rows[i+p]) & (2*mask+1) == 1 << j
               for i in range(t, len(rows)-p))
    print(j, p, t, gain(t), score(t-p,t), score(t,t+p), score(t+p,t+2*p))
# See ../../vocabulary/SeedSettling.lean, endpoint_after and next_wheel_flips.
T = 117324
print(87867, 16, T, gain(T), score(T-16,T), score(T,T+16), score(T+16,T+32))

print('Before [t-h,t), after [t,t+h). Controls t+2hi for i=-16 through +16, including t.')
print('Absolute rank counts magnitudes at least as large as the central one.')
print('t, h, before score, after score, change, absolute rank /33, gain, absolute rank /33, positive changes /33')
print('Arrival T of the 32 clock. Also show depth as time (a distinct date).')
for t in (T, 87867):
    for h in (32, 256, 1024):
        comparison(t, h)
print('Western contributions near T. Each block uses its own certified cut.')
print('Using only complete 256-row blocks with their recorded moving cuts.')
print('start tick, cut width, west per 32, whole score per 256, rest per 256')
for t in range(T//256*256-512, T//256*256+513, 256):
    assert np.all(cut[t:t+256] == cut[t])
    v = 2*west[t:t+256].astype('i8') - int(cut[t])
    assert np.all(v.reshape(8,32) == v[:32])
    print(t, cut[t], v[:32].sum(), score(t,t+256), score(t,t+256)-int(v.sum()))
for mode in ('fixed 256', 'scaled t/256'):
    print('Powers of two, window', mode)
    results = []
    for e in range(14, 24):
        t = 1 << e
        results.append(comparison(t, 256 if mode == 'fixed 256' else t//256))
    print('Positive changes, largest absolute changes, positive gains, largest absolute gains')
    print(sum(d>0 for d,r,g,s in results), sum(r==1 for d,r,g,s in results),
          sum(g>0 for d,r,g,s in results), sum(s==1 for d,r,g,s in results))

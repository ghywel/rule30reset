#!/usr/bin/env python3
"""Rows with an alternating centre: the kick word of an east and the west that goes with it.

Conventions (the kit's `u R` and `Psi R`, black first):
  rule 30:  new(j) = x(j-1) XOR (x(j) OR x(j+1));  the centre is site 0, black at even ticks, white at odd ticks;
  the east R is sites 1, 2, ...;  kick sample s is site 1 at tick 2s+1 (a white tick);
  the west that makes the centre alternate is unique: column -1 is black at black ticks and the complement of
  the kick at white ticks, and each column further west follows from the two columns east of it:
      x(j-1, t) = x(j, t+1) XOR (x(j, t) OR x(j+1, t)).
  N kick samples give the first 2N cells of the west.

Usage:  claudeCloud_two_tail_rows.py N out.json      (N = number of kick samples; the west is computed to 2N cells)
"""
import sys, json, time, hashlib

# the kit's two 34-cell travelling tiles (Rule30MovingWaves.TravellingCode): 12-bit time profiles per offset
ZERO = [2868, 3242, 2734, 2769, 1321, 1721, 2469, 1381, 1367, 2772, 3372, 2738, 2986, 1131, 2644, 3674, 2406, 2389,
        1493, 1323, 2868, 3242, 2734, 2769, 1321, 1721, 2469, 1381, 1367, 3028, 3116, 2610, 2602, 1323]
ONE = [2868, 3242, 2734, 2769, 1321, 1721, 2469, 1381, 1367, 3028, 3116, 2610, 2602, 1323, 2868, 3242, 2734, 2769,
       1321, 1721, 2469, 1381, 1367, 2772, 3372, 2738, 2986, 1131, 2644, 3674, 2406, 2389, 1493, 1323]
TILE = [''.join(str(v & 1) for v in ZERO), ''.join(str(v & 1) for v in ONE)]   # the tiles at time 0


def thue_morse(q):
    return bin(q).count('1') & 1


def fibonacci_word(n):
    a, b = '0', '01'
    while len(b) < n:
        a, b = b, b + a
    return b[:n]


def east_from_bits(bits):
    """bits: string, character i is site i+1.  Returns an integer with bit i = site i+1."""
    return int(bits[::-1], 2) if bits else 0


def wave_east(code, width):
    """Site j >= 1 carries the kit's coded field at time 0: tile number j // 34, offset j % 34."""
    ntiles = width // 34 + 2
    s = ''.join(TILE[code(q)] for q in range(ntiles))
    return s[1:width + 1]


def tm_east(width):
    return ''.join(str(thue_morse(j)) for j in range(width))


def with_prefix(prefix_bits, tail_bits, width):
    return (prefix_bits + tail_bits)[:width]


def kick_word(bits, N):
    """Kick samples 0..N-1 of the east given by `bits` (needs 2N+2 cells).  Returns an integer, bit s = sample s."""
    assert len(bits) >= 2 * N + 2
    width = 2 * N + 2
    y = east_from_bits(bits[:width])
    u = 0
    mask = (1 << width) - 1
    for s in range(N):
        y = (((y << 1) | 1) ^ (y | (y >> 1))) & mask      # tick 2s -> 2s+1 beside a black centre
        if y & 1:
            u |= 1 << s
        y = ((y << 1) ^ (y | (y >> 1))) & mask            # tick 2s+1 -> 2s+2 beside a white centre
        if s & 1023 == 1023:                              # cells beyond 2N+2-t can no longer reach site 1 in time
            width = 2 * N + 2 - 2 * (s + 1)
            mask = (1 << width) - 1
            y &= mask
    return u


def west_from_kicks(u, N):
    """The first 2N cells of the unique west beside the alternating centre.  Returns an integer, bit k-1 = site -k."""
    T = 2 * N                                    # ticks 0 .. 2N-1 of column -1 are known
    even = (4 ** (N + 1) - 1) // 3               # bits 0, 2, ..., 2N
    odd = 2 * (4 ** N - 1) // 3                  # bits 1, 3, ..., 2N-1
    spread = int(''.join(c + '0' for c in bin(u)[2:].zfill(N)), 2) if N else 0   # kick s -> bit 2s+1
    b = even                                     # column 0: black at even ticks, on ticks 0 .. 2N
    a = (even & ((1 << T) - 1)) | (odd & ~spread)    # column -1: black at even ticks, no kick at odd ticks
    w = 0
    length = T
    k = 1
    while length >= 1:
        if a & 1:
            w |= 1 << (k - 1)
        new = ((a >> 1) ^ (a | b)) & ((1 << (length - 1)) - 1)
        b, a = a, new
        length -= 1
        k += 1
    return w


def period_scan(w, L, pmax):
    """For each p <= pmax: the last k with W(k) != W(k+p), k+p <= L.  A tail of period p must start after it."""
    best = None           # the p whose far end agrees with itself for longest
    found = None          # smallest p for which the outer half of the computed west has period p
    worst_run = 0
    for p in range(1, pmax + 1):
        x = (w ^ (w >> p)) & ((1 << (L - p)) - 1)
        last = x.bit_length()                 # cells last and last+p differ; none further out do
        run = L - p - last                    # cells k = last+1 .. L-p agree with k+p
        if run > worst_run:
            worst_run, best = run, p
        if found is None and last <= L // 2 and run >= 4 * p:
            found = (p, last)
    return found, best, worst_run


def longest_stretches(w, L, pmax, keep=5):
    """For each p <= pmax the longest run of cells k with W(k) = W(k+p); returns the `keep` longest as (cells, p)."""
    best = []
    for p in range(1, pmax + 1):
        x = (w ^ (w >> p)) & ((1 << (L - p)) - 1)
        s = bin(x)[2:].zfill(L - p)
        best.append((max(len(z) for z in s.split('1')), p))
    best.sort(reverse=True)
    return best[:keep]


def gaps_of(u, N):
    pos = [s for s in range(N) if (u >> s) & 1]
    return pos, [b - a for a, b in zip(pos, pos[1:])]


def describe(name, bits, N, note):
    t0 = time.time()
    u = kick_word(bits, N)
    pos, gaps = gaps_of(u, N)
    # from which kick on are all gaps 3 or 5 / from which sample on is the word periodic
    last_bad = max([i for i, g in enumerate(gaps) if g not in (3, 5)], default=-1)
    trap_from = pos[last_bad + 1] if last_bad + 1 < len(pos) else None
    kick_period = None
    for p in range(1, 400):
        x = (u ^ (u >> p)) & ((1 << (N - p)) - 1)
        if x.bit_length() <= N // 2:
            kick_period = (p, x.bit_length())
            break
    w = west_from_kicks(u, N)
    L = 2 * N
    found, best, run = period_scan(w, L, L // 2)
    stretches = longest_stretches(w, L, 400)
    runs5 = runs3555 = 0                     # longest run of 5-gaps; longest stretch of the gap pattern 3555
    cur = 0
    for g in gaps:
        cur = cur + 1 if g == 5 else 0
        runs5 = max(runs5, cur)
    cur = 0
    for i in range(4, len(gaps)):
        cur = cur + 1 if (gaps[i] == gaps[i - 4] and sorted(gaps[i - 3:i + 1]) == [3, 5, 5, 5]) else 0
        runs3555 = max(runs3555, cur + 4 if cur else 0)
    hist = {}
    for g in gaps:
        hist[g] = hist.get(g, 0) + 1
    res = {
        'name': name, 'note': note, 'kick_samples': N, 'west_cells': L,
        'east_first_68': bits[:68],
        'kick_sha256': hashlib.sha256(bin(u)[2:].zfill(N)[::-1].encode()).hexdigest(),
        'west_sha256': hashlib.sha256(bin(w)[2:].zfill(L)[::-1].encode()).hexdigest(),
        'kicks': len(pos), 'gap_histogram': {str(k): v for k, v in sorted(hist.items())},
        'all_gaps_3_or_5_from_sample': trap_from,
        'kick_word_period': kick_period,
        'kick_first_120': bin(u)[2:].zfill(N)[::-1][:120],
        'west_first_120': bin(w)[2:].zfill(L)[::-1][:120],
        'west_black_share': bin(w).count('1') / L,
        'west_period_found': found,
        'west_longest_far_agreement': {'p': best, 'cells': run},
        'west_longest_stretches_p_le_400': [{'cells': c, 'p': p} for c, p in stretches],
        'kick_longest_run_of_5_gaps': runs5, 'kick_longest_3555_stretch_in_gaps': runs3555,
        'seconds': round(time.time() - t0, 1),
    }
    return res, u, w


def main():
    N = int(sys.argv[1])
    out = sys.argv[2]
    width = 2 * N + 2
    fib = fibonacci_word(width // 34 + 4)
    tm = tm_east(width)
    rows = [
        ('wave-const', wave_east(lambda q: 0, width), 'tiles coded by the all-zero message: a spatially periodic east'),
        ('wave-thue-morse', wave_east(thue_morse, width), 'tiles coded by the Thue-Morse word: an aperiodic east'),
        ('wave-fibonacci', wave_east(lambda q: int(fib[q]), width), 'tiles coded by the Fibonacci word: an aperiodic east'),
        ('thue-morse', tm, 'the Thue-Morse word itself as the east'),
        ('empty', '0' * width, 'the all-white east (the kit: enters the trap at tick 293)'),
        ('ether-lock+thue-morse', with_prefix('11111' + '0' * 19, tm, width),
         'five black cells then nineteen white (a period-two lock), then Thue-Morse'),
        ('seven-lock+thue-morse', with_prefix(bin(157190921)[2:].zfill(28)[::-1][:28] + '0', tm, width),
         'the 28-cell prefix of S12 with a white cell at site 29 (seven-lock), then Thue-Morse'),
    ]
    results = []
    kicks = {}
    for name, bits, note in rows:
        res, u, w = describe(name, bits, N, note)
        kicks[name] = u
        results.append(res)
        print(json.dumps(res), flush=True)
    same = kicks['wave-const'] == kicks['wave-thue-morse'] == kicks['wave-fibonacci']
    summary = {'N': N, 'wave_kick_words_identical': same, 'rows': results}
    json.dump(summary, open(out, 'w'), indent=1)
    print('the three wave easts have one kick word:', same)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""The gate of the rhythm 10: exhaustive checks by plain rule 30 (written after the K121 registration).

Statement.  Beside the alternating centre (black at even ticks), suppose sites 1..6 hold 000011 at an even tick g.
Then site 1 is black at tick g+1 (a kick) and white at g+3 (no kick), and
  * if sites 7 and 8 are not both white at tick g, sites 1..6 hold 000011 again at tick g+4;
  * if both are white, there is a kick at g+5, none at g+7, and the kick due at g+9 is missing.
Conversely every east whose kick word begins 1,0,1,0,... (11 samples) holds 000011 on sites 1..6 at ticks 0, 4, 8.
So the kick word begins (10)^(n+2) 0 exactly when sites 1..6 hold 000011 at tick 0 and the gate (sites 7, 8 both
white at a tick 4i) first opens at i = n.

  check       the two exhaustive checks
  exits K     exact shares: among all 2^K fillings of sites 7..6+K behind 000011, how many open the gate first
              at period 0, 1, 2, ... (periods whose kick lies inside the cells' light cone)
  hazard TRIALS PERIODS SEED
              random fillings of sites 7.. behind 000011 (enough cells for the light cone): how many first open
              the gate at each period, how many never do within PERIODS, and the exit rate among those still in
  ether KMAX TRIALS SEED
              the east starts with k rings of the ether (0000111 repeated, the row of the rhythm 10 at a gate
              tick), k = 1..KMAX, then random cells: how many fillings still open the gate, and when
Usage: claudeCloud_gate_check.py check | exits K | hazard TRIALS PERIODS SEED | ether KMAX TRIALS SEED   [out.json]
"""
import sys, json, itertools, collections, random


def run(cells, ticks):
    """cells: sites 1.. at an even tick; the centre is black at that tick.  Rows for `ticks` further ticks."""
    row = list(cells)
    out = [row]
    for d in range(ticks):
        c = 1 if d % 2 == 0 else 0
        ext = [c] + row + [0]
        row = [ext[i - 1] ^ (ext[i] | ext[i + 1]) for i in range(1, len(ext) - 1)]
        out.append(row)
    return out


def check():
    K = 12
    bad = shut = opened = 0
    for fill in itertools.product((0, 1), repeat=K):
        h = run([0, 0, 0, 0, 1, 1] + list(fill), 10)       # cells read below lie inside the light cone of sites <= 18
        if fill[0] == 0 and fill[1] == 0:
            opened += 1
            ok = h[1][0] == 1 and h[3][0] == 0 and h[5][0] == 1 and h[7][0] == 0 and h[9][0] == 0
        else:
            shut += 1
            ok = h[1][0] == 1 and h[3][0] == 0 and h[4][:6] == [0, 0, 0, 0, 1, 1]
        bad += not ok
    N = 11
    pats = collections.defaultdict(collections.Counter)
    count = 0
    for y in range(1 << (2 * N)):
        z = y
        good = True
        snap = {}
        for s in range(N):
            if 2 * s in (0, 4, 8):
                snap[2 * s] = z & 63
            z = ((z << 1) | 1) ^ (z | (z >> 1))
            if (z & 1) != (1 if s % 2 == 0 else 0):
                good = False
                break
            z = (z << 1) ^ (z | (z >> 1))
        if good:
            count += 1
            for t, v in snap.items():
                pats[t][format(v, '06b')[::-1]] += 1
    res = {'forward': {'fillings_of_sites_7_to_18': 1 << K, 'gate_shut': shut, 'gate_open': opened, 'failures': bad},
           'backward': {'east_cells': 2 * N, 'kicks': N, 'easts_with_the_rhythm': count,
                        'sites_1_to_6_at_ticks': {str(t): dict(pats[t]) for t in sorted(pats)}}}
    print(json.dumps(res, indent=1))
    return res


def exits(K):
    """Sites 1..6 = 000011, sites 7..6+K free.  First sample where the kick word leaves 1,0,1,0,...  A first
    departure at sample 2n+4 is a gate that first opens at period n; samples below (6+K)/2 are exact."""
    S = (6 + K) // 2
    base = 0b110000                                   # bit i = site i+1: sites 5, 6 black
    counts = collections.Counter()
    for f in range(1 << K):
        z = base | (f << 6)
        dep = None
        for s in range(S):
            z = ((z << 1) | 1) ^ (z | (z >> 1))
            if (z & 1) != (1 if s % 2 == 0 else 0):
                dep = s
                break
            z = (z << 1) ^ (z | (z >> 1))
        counts[dep] += 1
    total = 1 << K
    rows = []
    for dep in sorted(k for k in counts if k is not None):
        assert dep % 2 == 0 and dep >= 4, 'a departure can only be a missing kick at an even sample from 4 on'
        rows.append({'gate_first_opens_at_period': (dep - 4) // 2, 'fillings': counts[dep], 'share': counts[dep] / total})
    res = {'K': K, 'fillings': total, 'samples_exact': S, 'rows': rows,
           'still_in_the_rhythm': counts[None], 'share_still_in': counts[None] / total}
    print(json.dumps(res, indent=1))
    return res


def first_opening(z, periods):
    """z: east as an integer (bit i = site i+1) with 000011 on sites 1..6 at tick 0.  The first period at which
    sites 7, 8 are both white at tick 4*period, or None.  Also asserts the lemma: the wall is back each time."""
    for n in range(periods):
        assert z & 63 == 0b110000, 'the wall 000011 must stand at every gate tick while the gate has stayed shut'
        if (z >> 6) & 3 == 0:
            return n
        for _ in range(2):
            z = ((z << 1) | 1) ^ (z | (z >> 1))
            z = (z << 1) ^ (z | (z >> 1))
    return None


def hazard(trials, periods, seed):
    rng = random.Random(seed)
    cells = 4 * periods + 16
    counts = collections.Counter()
    late = []
    for _ in range(trials):
        f = rng.getrandbits(cells)
        n = first_opening(0b110000 | (f << 6), periods)
        counts[n] += 1
        if n is not None and n >= periods // 2:
            late.append((n, format(f, '0%db' % cells)[::-1][:4 * n + 10]))
    rows, alive = [], trials
    edges = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024]
    for a, b in zip(edges, edges[1:]):
        if a >= periods:
            break
        b = min(b, periods)
        out = sum(counts[n] for n in range(a, b))
        rows.append({'periods': [a, b - 1], 'still_in_at_start': alive, 'first_openings': out,
                     'rate_per_period': (out / alive / (b - a)) if alive else None})
        alive -= out
    res = {'trials': trials, 'periods': periods, 'seed': seed, 'cells_filled_at_random': cells, 'rows': rows,
           'never_opened_within_periods': counts[None], 'share_never': counts[None] / trials,
           'latest_first_opening': max((n for n in counts if n is not None), default=None),
           'late_examples_sites_7_on': sorted(late)[-3:]}
    print(json.dumps(res, indent=1))
    return res


def ether(kmax, trials, seed):
    rng = random.Random(seed)
    rows = []
    for k in range(1, kmax + 1):
        periods = 30 * k + 120
        cells = 4 * periods + 16
        base = int(('0000111' * k)[::-1], 2)
        times = []
        for _ in range(trials):
            n = first_opening(base | (rng.getrandbits(cells) << (7 * k)), periods)
            if n is not None:
                times.append(n)
        times.sort()
        rows.append({'ether_rings': k, 'ether_cells': 7 * k, 'trials': trials, 'periods_watched': periods,
                     'gate_opened': len(times), 'share': len(times) / trials,
                     'earliest_period': times[0] if times else None,
                     'median_period': times[len(times) // 2] if times else None,
                     'latest_period': times[-1] if times else None})
        print(json.dumps(rows[-1]), flush=True)
    return {'seed': seed, 'rows': rows}


if __name__ == '__main__':
    if sys.argv[1] == 'ether':
        r = ether(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif sys.argv[1] == 'check':
        r = check()
    elif sys.argv[1] == 'exits':
        r = exits(int(sys.argv[2]))
    else:
        r = hazard(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    if sys.argv[-1].endswith('.json'):
        json.dump(r, open(sys.argv[-1], 'w'), indent=1)

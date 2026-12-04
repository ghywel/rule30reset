#!/usr/bin/env python3
"""claudeCloud_relative_time.py: Rule 30 read in relative time (ledger K123).

Rule 30, black first: new(j) = x(j-1) XOR (x(j) OR x(j+1)). Two histories A and B differ at tick 0 at site 0
only (A white, B black). T(j) is the first tick at which they differ at site j: the tick at which site j first
hears the news. The age of a cell (j, t) is t - T(j). On the east T(j) = j in every background. On the west
T is a jagged staircase that depends on the pair.

  laws SEED                     the exact statements of the note, checked on small exhaustive and random cases
  clocks PAIRS TICKS SEED AGES  fair random backgrounds: the western clock, its two kinds of wait, the copy that
                                is white at each newly reached site, and the damage at each age on both arms
  masked DEPTH SEED             replay of the construction of I419: a common west that never hears the flip
  seed TICKS                    the single black cell: where its settled western wheels end, read as a clock

Every mode prints one JSON object. Rows are Python integers (site j at bit j + OFF).
"""
import json
import random
import sys
from collections import Counter


def step(x):
    return (x << 1) ^ (x | (x >> 1))


# ------------------------------------------------------------------ laws

def diagram(row, ticks, mask):
    rows = [row]
    for _ in range(ticks):
        row = step(row) & mask
        rows.append(row)
    return rows


def law_shear(rng, trials, half, ticks):
    """a(j, s) = x(j, j + s). Every slice obeys a(j, s+1) = a(j-1, s+1) XOR (a(j, s) OR a(j+1, s-1)),
    and flipping the initial cell at -m flips every cell of slice m and no cell of an earlier slice."""
    n = 2 * half + 1
    mask = (1 << n) - 1
    cells = flips = 0
    for _ in range(trials):
        x0 = rng.getrandbits(n)
        rows = diagram(x0, ticks, mask)

        def x(j, t, rows=rows):
            return (rows[t] >> (j + half)) & 1

        def ok(j, t):
            return abs(j) + t <= half - 1

        for t in range(ticks):
            for j in range(-half + t + 2, half - t - 1):
                s = t - j
                # a(j, s+1) = x(j, t+1); a(j-1, s+1) = x(j-1, t); a(j, s) = x(j, t); a(j+1, s-1) = x(j+1, t)
                assert x(j, t + 1) == x(j - 1, t) ^ (x(j, t) | x(j + 1, t))
                cells += 1
        m = rng.randrange(0, half // 2)
        rows2 = diagram(x0 ^ (1 << (-m + half)), ticks, mask)
        for t in range(ticks + 1):
            for j in range(-half + t + 1, half - t):
                d = ((rows[t] ^ rows2[t]) >> (j + half)) & 1
                s = t - j
                if s == m and j >= -m:
                    assert d == 1, ('slice not flipped', m, j, t)
                    flips += 1
                elif s < m:
                    assert d == 0, ('earlier slice changed', m, j, t)
    return {'recurrence cells checked': cells, 'slice cells flipped': flips}


def law_east(rng, trials, half, ticks):
    """Flip at site 0: T(j) = j on the east; the age-one damage at site j is the parity of the white
    background cells among x(i+1, i), i = 0..j (the line one step ahead of the flip's ray)."""
    n = 2 * half + 1
    mask = (1 << n) - 1
    checked = 0
    for _ in range(trials):
        a0 = rng.getrandbits(n) & ~(1 << half)
        ra = diagram(a0, ticks, mask)
        rb = diagram(a0 | (1 << half), ticks, mask)
        par = 0
        for j in range(0, ticks - 1):
            if 2 * j + 3 > half:
                break
            for t in range(j):
                assert ((ra[t] ^ rb[t]) >> (j + half)) & 1 == 0
            assert ((ra[j] ^ rb[j]) >> (j + half)) & 1 == 1
            par ^= 1 - ((ra[j] >> (j + 1 + half)) & 1)
            assert ((ra[j + 1] ^ rb[j + 1]) >> (j + half)) & 1 == par
            checked += 1
    return {'east sites checked': checked}


def west_clock(ra, rb, half, ticks):
    """First arrivals west of the flip, read from two stored diagrams. Returns {site: tick}."""
    T = {0: 0}
    front = 0
    for t in range(1, ticks + 1):
        d = ra[t] ^ rb[t]
        if front - 1 + half >= 0 and (d >> (front - 1 + half)) & 1:
            front -= 1
            T[front] = t
    return T


def law_retimed(rng, trials, half, ticks):
    """Y_j(s) = x(j, T(j) + s). On every reached site
    Y_j(s+1) = Y_{j-1}(s + T(j) - T(j-1)) XOR (Y_j(s) OR Y_{j+1}(s + T(j) - T(j+1))).
    West of the flip the inner neighbour is read at an age at least s + 1, the outer one at an age below s.
    The flip's own column is the only one that reads both neighbours at ages below s + 1."""
    n = 2 * half + 1
    mask = (1 << n) - 1
    checked = 0
    inner_newer = outer_older = True
    for _ in range(trials):
        a0 = rng.getrandbits(n) & ~(1 << half)
        ra = diagram(a0, ticks, mask)
        rb = diagram(a0 | (1 << half), ticks, mask)
        T = west_clock(ra, rb, half, ticks)
        for j in range(1, half // 4):
            T[j] = j
        for rows in (ra, rb):
            def Y(j, s, rows=rows):
                return (rows[T[j] + s] >> (j + half)) & 1
            for j in T:
                if j - 1 not in T or j + 1 not in T:
                    continue
                for s in range(0, 40):
                    t = T[j] + s
                    if t + 1 > ticks or abs(j) + t + 2 > half:
                        break
                    sl = s + T[j] - T[j - 1]
                    sr = s + T[j] - T[j + 1]
                    assert Y(j, s + 1) == Y(j - 1, sl) ^ (Y(j, s) | Y(j + 1, sr))
                    checked += 1
                    if j < 0:
                        inner_newer &= sr >= s + 1
                        outer_older &= sl <= s - 1
                    if j > 0:
                        inner_newer &= sl == s + 1
                        outer_older &= sr == s - 1
    return {'retimed cells checked': checked, 'inner neighbour never older than the new cell': inner_newer,
            'outer neighbour always older': outer_older}


def law_hearing(rng, trials, n):
    """Two half-lines share one driving column c at site 0. Change one driver bit c(s+1), nothing else.
    East: every cell (k, k+s+1) flips. West, from a common west: the cells (-k, k+s+1) flip for k below the
    first k >= 1 with x(-k, k+s) black, and not at that k."""
    checked = 0
    for _ in range(trials):
        c = [rng.getrandbits(1) for _ in range(2 * n + 2)]
        e0 = [rng.getrandbits(1) for _ in range(3 * n + 4)]     # sites 1..
        w0 = [rng.getrandbits(1) for _ in range(3 * n + 4)]     # sites -1..
        s = rng.randrange(0, n)

        def run(c):
            east = [e0[:]]
            west = [w0[:]]
            for t in range(2 * n + 1):
                e, w = east[-1], west[-1]
                ne = [(c[t] if i == 0 else e[i - 1]) ^ (e[i] | e[i + 1]) for i in range(len(e) - 1)]
                nw = [w[i + 1] ^ (w[i] | (c[t] if i == 0 else w[i - 1])) for i in range(len(w) - 1)]
                east.append(ne)
                west.append(nw)
            return east, west
        c2 = c[:]
        c2[s + 1] ^= 1
        e1, w1 = run(c)
        e2, w2 = run(c2)
        for k in range(1, n - s):
            assert e1[k + s + 1][k - 1] != e2[k + s + 1][k - 1]
            checked += 1
        blocked = False
        for k in range(1, n - s):
            if w1[k + s][k - 1] == 1:
                blocked = True
            differs = w1[k + s + 1][k - 1] != w2[k + s + 1][k - 1]
            assert differs == (not blocked), (k, s, blocked, differs)
            checked += 1
    return {'cells checked': checked}


def law_small_exhaustive():
    """Every background on 15 cells, flip at the middle: the western front moves from j to j-1 at the next tick
    exactly when the two copies differ at j and the common cell at j-1 is white."""
    half = 7
    n = 15
    mask = (1 << n) - 1
    cases = 0
    for a0 in range(1 << n):
        if (a0 >> half) & 1:
            continue
        a, b = a0, a0 | (1 << half)
        front = 0
        for t in range(3):
            d = a ^ b
            ahead = (a >> (front - 1 + half)) & 1
            df = (d >> (front + half)) & 1
            a, b = step(a) & mask, step(b) & mask
            moved = ((a ^ b) >> (front - 1 + half)) & 1
            assert moved == (df & (1 - ahead))
            assert ((a ^ b) & ((1 << (front - 1 + half)) - 1)) == 0
            if moved:
                front -= 1
            cases += 1
    return {'front updates checked': cases}


def laws(seed):
    rng = random.Random(seed)
    out = {'seed': seed}
    out['shear'] = law_shear(rng, 40, 60, 24)
    out['east clock and age-one parity'] = law_east(rng, 200, 400, 120)
    out['retimed update'] = law_retimed(rng, 60, 700, 300)
    out['hearing depth'] = law_hearing(rng, 300, 40)
    out['west front, exhaustive'] = law_small_exhaustive()
    return out


# ---------------------------------------------------------------- clocks

def one_pair(seed, ticks, ages):
    rng = random.Random(seed)
    west = ticks + ticks // 2 + 16
    je = ticks // 4
    east = ticks + je + 80
    n = west + east + 1
    mask = (1 << n) - 1
    OFF = west
    A = rng.getrandbits(n) & ~(1 << OFF)
    B = A | (1 << OFF)
    front = 0
    tfront = 0
    delays = Counter()
    holds = Counter()           # (front cell differs, cell ahead black) at ticks without an advance
    phase = []
    imm = []
    wage = [[0, 0] for _ in range(ages + 1)]
    eage = [[0, 0] for _ in range(ages + 1)]
    arrived = {0: 0}            # tick -> western site first reached at that tick
    lag = {}
    for t in range(ticks):
        d = A ^ B
        for s in range(ages + 1):
            w = arrived.get(t - s)
            if w is not None and w < 0:
                wage[s][0] += (d >> (w + OFF)) & 1
                wage[s][1] += 1
            j = t - s
            if 1 <= j <= je:
                eage[s][0] += (d >> (j + OFF)) & 1
                eage[s][1] += 1
        for key in [k for k in arrived if k < t - ages]:
            del arrived[key]
        f = front
        assert f - 3 > -west + t, 'window too small'
        ahead = (A >> (f - 1 + OFF)) & 1
        df = (d >> (f + OFF)) & 1
        A = step(A) & mask
        B = step(B) & mask
        if df and not ahead:
            front = f - 1
            delays[t - tfront] += 1
            imm.append(1 if t == tfront else 0)
            tfront = t + 1
            arrived[t + 1] = front
            phase.append((A >> (front + OFF)) & 1)      # 1: copy A is black, so copy B is the white one
            k = -front
            if k & (k - 1) == 0:
                lag[k] = t + 1 - k
        else:
            holds[(df, ahead)] += 1
    k = -front
    tab = Counter(zip(phase, imm[1:] + [None]))
    return {'reached': k, 'last arrival': tfront, 'delays': dict(delays),
            'holds': {'%d%d' % key: v for key, v in holds.items()},
            'phase ones': sum(phase), 'phase switches': sum(1 for i in range(1, k) if phase[i] != phase[i - 1]),
            'immediate': sum(imm[1:]), 'passages': len(imm) - 1,
            'phase by next immediate': {'%d%s' % key: v for key, v in tab.items() if key[1] is not None},
            'wage': wage, 'eage': eage, 'lag': lag}


def clocks(pairs, ticks, seed, ages):
    from multiprocessing import Pool
    with Pool(4) as pool:
        res = pool.starmap(one_pair, [(seed * 100003 + i, ticks, ages) for i in range(pairs)])
    out = {'pairs': pairs, 'ticks': ticks, 'seed': seed}
    speeds = [r['reached'] / r['last arrival'] for r in res]
    mean = sum(speeds) / pairs
    sd = (sum((v - mean) ** 2 for v in speeds) / (pairs - 1)) ** 0.5
    out['west speed, mean over pairs'] = round(mean, 5)
    out['west speed, standard error'] = round(sd / pairs ** 0.5, 5)
    out['west speed, pooled'] = round(sum(r['reached'] for r in res) / sum(r['last arrival'] for r in res), 5)
    out['sites reached, total'] = sum(r['reached'] for r in res)
    delays = Counter()
    for r in res:
        delays.update(r['delays'])
    tot = sum(delays.values())
    out['passages'] = tot
    out['wait distribution (extra ticks: share)'] = {str(k): round(delays[k] / tot, 5) for k in range(0, 17)}
    out['longest wait'] = max(delays)
    out['mean wait'] = round(sum(k * v for k, v in delays.items()) / tot, 4)
    holds = Counter()
    for r in res:
        holds.update(r['holds'])
    ht = sum(holds.values())
    out['waiting ticks by kind'] = {
        'front differs, cell ahead black': round(holds['11'] / ht, 5),
        'front agrees, cell ahead white': round(holds['00'] / ht, 5),
        'front agrees, cell ahead black': round(holds['01'] / ht, 5)}
    reached = sum(r['reached'] for r in res)
    out['white copy is B, share'] = round(sum(r['phase ones'] for r in res) / reached, 5)
    out['white copy changes between neighbours, share'] = round(
        sum(r['phase switches'] for r in res) / (reached - pairs), 5)
    passages = sum(r['passages'] for r in res)
    out['immediate passage, share'] = round(sum(r['immediate'] for r in res) / passages, 5)
    tab = Counter()
    for r in res:
        tab.update(r['phase by next immediate'])
    out['white copy by next passage immediate (counts)'] = dict(sorted(tab.items()))
    out['west damage by age'] = [round(sum(r['wage'][s][0] for r in res) / sum(r['wage'][s][1] for r in res), 5)
                                 for s in range(ages + 1)]
    out['east damage by age'] = [round(sum(r['eage'][s][0] for r in res) / sum(r['eage'][s][1] for r in res), 5)
                                 for s in range(ages + 1)]
    out['cells per age, west'] = sum(r['wage'][ages][1] for r in res)
    out['cells per age, east'] = sum(r['eage'][ages][1] for r in res)
    lag = {}
    for r in res:
        for k, v in r['lag'].items():
            lag.setdefault(int(k), []).append(v)
    out['lag at site -k (mean over pairs that reached it, pairs)'] = {
        str(k): [round(sum(v) / len(v), 2), len(v)] for k, v in sorted(lag.items())}
    return out


# ---------------------------------------------------------------- masked

def thue(n):
    return [bin(i).count('1') & 1 for i in range(n)]


def masked_one(east_bits, depth, rule, rng):
    """Sites 1.. carry east_bits (white beyond). Site 0 is the flip. Site -1 is driven by g: black whenever the
    two copies differ at site 0, chosen by `rule` whenever they agree. The west is then decoded from g and the
    column at site 0, and both whole rows are run again by ordinary Rule 30."""
    ya = 0
    for i, b in enumerate(east_bits):
        ya |= b << (i + 1)
    yb = ya | 1
    g = c0 = c0b = 0
    free = 0
    gaps = Counter()
    last = -1
    for t in range(depth):
        a, b = ya & 1, yb & 1
        if a == b:
            free += 1
            gaps[t - last] += 1
            last = t
            bit = {'coin': rng.getrandbits(1), 'white': 0, 'black': 1}[rule]
        else:
            bit = 1
        g |= bit << t
        c0 |= a << t
        c0b |= b << t
        ya = ((ya << 1) | bit) ^ (ya | (ya >> 1))
        yb = ((yb << 1) | bit) ^ (yb | (yb >> 1))
    # columns west of the flip: C[0] = g (site -1), then by the inverse rule
    C = [g, ((g >> 1) ^ (g | c0)) & ((1 << (depth - 1)) - 1)]
    assert C[1] == ((g >> 1) ^ (g | c0b)) & ((1 << (depth - 1)) - 1)
    for m in range(2, depth):
        C.append(((C[m - 1] >> 1) ^ (C[m - 1] | C[m - 2])) & ((1 << (depth - m)) - 1))
    west = [C[m] & 1 for m in range(depth)]             # initial sites -1, -2, ..., -depth
    OFF = depth
    A = 0
    for m, b in enumerate(west):
        A |= b << (OFF - 1 - m)
    for i, b in enumerate(east_bits):
        A |= b << (OFF + 1 + i)
    B = A | (1 << OFF)
    bad = 0
    colbad = 0
    eastdiff = 0
    for t in range(depth):
        d = A ^ B
        valid = ((1 << OFF) - 1) & ~((1 << t) - 1)       # sites -depth + t .. -1
        if d & valid:
            bad += 1
        if (A >> (OFF - 1)) & 1 != (g >> t) & 1:
            colbad += 1
        eastdiff += (d >> (OFF + t)) & 1
        A, B = step(A), step(B)
    # a finite scan for an eventual period of the west (not a proof of anything)
    fit = None
    for p in range(1, depth // 4):
        if all(west[i] == west[i + p] for i in range(depth // 2, depth - p)):
            fit = p
            break
    return {'depth': depth, 'ticks at which the copies agree at the flip site': free,
            'share': round(free / depth, 4),
            'longest stretch of disagreement': max(gaps) - 1,
            'ticks with a western difference': bad, 'ticks where site -1 is not the driver': colbad,
            'east ray cells that differ': eastdiff,
            'black share of the west': round(sum(west) / depth, 4),
            'period fitting the far half of the decoded west': fit,
            'west, first 64 cells from site -1': ''.join(map(str, west[:64]))}


def masked(depth, seed):
    rng = random.Random(seed)
    easts = {'all white': [0] * 4,
             'fair coin': [rng.getrandbits(1) for _ in range(depth + 8)],
             'Thue-Morse': thue(depth + 8),
             'ether 0000111': [1 if i % 7 >= 4 else 0 for i in range(depth + 8)],
             'all black': [1] * (depth + 8)}
    out = {'depth': depth, 'seed': seed}
    for name, e in easts.items():
        for rule in ('coin', 'white', 'black'):
            out['%s east, free choice %s' % (name, rule)] = masked_one(e, depth, rule, rng)
    return out


# ------------------------------------------------------------------ seed

def seed_onsets(ticks, wheels, period=16):
    """Wheel j is the left diagonal D_j(t) = x(-t + j, t) of the single black cell. For j below 53,207 its final
    period divides 16 (kit: Rule30LeftReset with the white wheels of Rule30SeedLeftSide). Its onset, measured to
    the horizon `ticks`, is one more than the last tick t with D_j(t) != D_j(t + 16)."""
    rows = [1 << ticks]
    for _ in range(ticks):
        rows.append(step(rows[-1]))
    mask = (1 << wheels) - 1
    V = [(rows[t] >> (ticks - t)) & mask for t in range(ticks + 1)]
    onset = [0] * wheels
    seen = 0
    for t in range(ticks - period, -1, -1):
        new = (V[t] ^ V[t + period]) & ~seen
        seen |= new
        while new:
            b = new & -new
            onset[b.bit_length() - 1] = t + 1
            new ^= b
    return onset


def seed(ticks):
    wheels = ticks // 2
    onset = seed_onsets(ticks, wheels)
    short = seed_onsets(3 * ticks // 4, 3 * wheels // 4)
    use = int(0.6 * ticks)                 # ticks at which the front is read
    # the lowest wheel not yet settled for good, tick by tick; its site is -t + E(t)
    E = []
    j = 0
    for t in range(use):
        while j < wheels and onset[j] <= t:
            j += 1
        E.append(j)
    agree = sum(1 for w in range(min(E[int(0.45 * ticks)], len(short))) if onset[w] == short[w])
    out = {'ticks': ticks, 'wheels': wheels, 'front read to tick': use,
           'wheels below the front at tick 0.45*ticks': E[int(0.45 * ticks)],
           'of these, onsets equal at a horizon of 0.75*ticks': agree}
    C = {0: 0}                              # first tick at which the front is at or west of site -k
    rec = 0
    for t in range(use):
        f = -t + E[t]
        while f < rec:
            rec -= 1
            C[-rec] = t
    k = -rec
    out['sites reached'] = k
    out['onset over wheel index'] = {str(w): round(onset[w] / w, 4)
                                     for w in (100, 1000, 2000, 5000, 10000, 15000) if w < E[-1]}
    out['front site over tick'] = {str(t): round((t - E[t]) / t, 4)
                                   for t in (1000, 2000, 5000, 10000, 20000) if t < use}
    half = k // 2
    out['speed over the second half of the sites reached'] = round((k - half) / (C[k] - C[half]), 5)
    waits = Counter(C[i + 1] - C[i] - 1 for i in range(1, k))
    tot = sum(waits.values())
    out['wait distribution (extra ticks: share)'] = {str(w): round(waits[w] / tot, 5) for w in range(0, 9)}
    out['negative waits (front jumped more than one site in a tick)'] = sum(v for w, v in waits.items() if w < 0)
    out['longest wait'] = max(waits)
    out['wheels that settle before some lower wheel, share'] = round(
        sum(1 for w in range(1, E[-1]) if onset[w] < max(onset[max(0, w - 40):w])) / E[-1], 4)
    return out


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'laws':
        res = laws(int(sys.argv[2]))
    elif mode == 'clocks':
        res = clocks(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif mode == 'masked':
        res = masked(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == 'seed':
        res = seed(int(sys.argv[2]))
    else:
        raise SystemExit(__doc__)
    print(json.dumps(res, indent=1))

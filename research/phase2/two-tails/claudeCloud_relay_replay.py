#!/usr/bin/env python3
"""claudeCloud_relay_replay.py: independent replay of gptIntel's relay results (ledger I417, I418; read in K123).

Conventions as in README.md of this folder: Rule 30 new(j) = x(j-1) XOR (x(j) OR x(j+1)); the ether is black at
site j and tick 0 exactly when j mod 7 is 5, 6 or 0, and repeats every four ticks; a ring is seven cells; a block
is four ticks. The observer at site m (a multiple of 7) opens at block n if at tick 4n the cells m+1..m+6 read
000011 and m+7, m+8 are both white, for the first time.

  transfer TRIALS SEED   whole-line runs: ether on every site up to 7k, a random east beyond. Compares the driven
                         gate with ordinary Rule 30 on the whole line and checks the deadlines 76m+14 and 76m+46.
  witness                the three finite easts printed in gate-passage.md: opening blocks at sites 14, 7 and 0,
                         and the restart row at the first opening of an eastern observer.
  strips                 the twenty-cell certificate: twenty cells kept, the next four refreshed with all sixteen
                         fillings at every block; no opening at block boundaries 0..18. Counts the strip states.
  molina TRIALS SEED     the column three cells east of the alternating observer, and site 4 at the opening block.

Each mode prints one JSON object.
"""
import json
import random
import sys

RING = '0000111'
WITNESS = {
    'one ring, eastern gate opening': '0000111000011001110000011111111111111111',
    'two rings, eastern gate opening':
        '000011100001110000110000011111011010011100100110000110110100001101001000010110111101',
    'three rings, arbitrary east':
        '0000111000011100001111101110111100000000100110000110101101000011010010000101101100100101',
}


def step(x):
    return (x << 1) ^ (x | (x >> 1))


def ether_table():
    ring = [1 if j % 7 in (5, 6, 0) else 0 for j in range(7)]
    tab = [ring]
    for _ in range(4):
        r = tab[-1]
        tab.append([r[(j - 1) % 7] ^ (r[j] | r[(j + 1) % 7]) for j in range(7)])
    assert tab[4] == tab[0]
    return tab[:4]


ETHER = ether_table()


def ether_row(lo, hi, t, off):
    """Integer with the ether on sites lo..hi at tick t (site j at bit j + off)."""
    r = ETHER[t % 4]
    x = 0
    for j in range(lo, hi + 1):
        if r[j % 7]:
            x |= 1 << (j + off)
    return x


def driven_first_opening(east, periods):
    """east: bit i = site i + 1. Centre held black at even ticks, white at odd ticks."""
    z = east
    for n in range(periods):
        if z & 63 != 0b110000:
            return ('wall lost', n)
        if (z >> 6) & 3 == 0:
            return ('open', n)
        for _ in range(2):
            z = ((z << 1) | 1) ^ (z | (z >> 1))
            z = (z << 1) ^ (z | (z >> 1))
    return ('shut', periods)


def whole_line(east_bits, ticks, observers=(0,)):
    """Ether on every site <= 0, east_bits on sites 1.. (white beyond). Returns the first tick at which a site
    <= 0 differs from the ether, the site where it does, and the opening block of each observer."""
    west = ticks + 12
    off = west
    x = ether_row(-west, 0, 0, off)
    for i, b in enumerate(east_bits):
        if b == '1' or b == 1:
            x |= 1 << (i + 1 + off)
    first = None
    opened = {}
    for t in range(ticks + 1):
        # sites -west + t .. 0 are still true cells of the infinite row
        lo = -west + t
        ref = ether_row(lo, 0, t, off)
        seg = x & (((1 << (off + 1)) - 1) & ~((1 << (lo + off)) - 1))
        if first is None and seg != ref:
            diff = seg ^ ref
            first = (t, [j for j in range(lo, 1) if (diff >> (j + off)) & 1])
        if t % 4 == 0:
            for m in observers:
                if m not in opened:
                    w = (x >> (m + 1 + off)) & 255
                    if w & 63 == 0b110000 and (w >> 6) & 3 == 0:
                        left = x & (((1 << (m + off + 1)) - 1) & ~((1 << (lo + off)) - 1))
                        intact = left == ether_row(lo, m, t, off)
                        opened[m] = (t // 4, intact)
        x = step(x)
    return first, opened


def transfer(trials, seed):
    rng = random.Random(seed)
    out = {'trials per ring count': trials, 'seed': seed}
    for k in (1, 2, 3, 4):
        deadline = {1: 14, 2: 46, 3: 90, 4: 122}[k]
        lowest = None
        opened_runs = agree = west_ok = restart_ok = restart_seen = 0
        for _ in range(trials):
            tail = [rng.getrandbits(1) for _ in range(900)]
            east_bits = [int(c) for c in RING * k] + tail
            e = 0
            for i, b in enumerate(east_bits):
                e |= b << i
            kind, n = driven_first_opening(e, 60)
            first, opened = whole_line(east_bits, 4 * 60 + 12, observers=tuple(range(0, 7 * k, 7)))
            if kind == 'open':
                opened_runs += 1
                # ordinary Rule 30: the first departure west of the gate is at the centre, at tick 4n + 10
                if first is not None and first[0] == 4 * n + 10 and first[1] == [0]:
                    agree += 1
                if opened.get(0, (None,))[0] == n:
                    west_ok += 1
                lowest = first[0] if lowest is None else min(lowest, first[0])
                # relay: an eastern observer opened first, with ether to its west, and the origin waited
                for m in range(7, 7 * k, 7):
                    if m in opened and opened[m][0] < n:
                        restart_seen += 1
                        need = {7: 8, 14: 19, 21: 27}[m]      # b(1), b(2), b(1) + b(2)
                        if opened[m][1] and n - opened[m][0] >= need:
                            restart_ok += 1
            else:
                assert kind == 'shut', kind
                if first is None:
                    agree += 0
        out['%d rings' % k] = {
            'opened within 60 blocks': opened_runs,
            'first departure at the centre at tick 4n+10, nothing west of it earlier': agree,
            'whole-line opening block equals the driven one': west_ok,
            'earliest departure tick seen': lowest, 'deadline of the theorem (no departure before)': deadline,
            'deadline respected': lowest is None or lowest >= deadline,
            'eastern observers that opened before the origin': restart_seen,
            'of these: ether to their west at that row, and the origin waited at least b': restart_ok}
    return out


def witness():
    out = {}
    for name, w in WITNESS.items():
        res = {}
        for fill in ('white', 'ether'):
            bits = w if fill == 'white' else w + ''.join(
                '1' if (j % 7) in (5, 6, 0) else '0' for j in range(len(w) + 1, len(w) + 400))
            first, opened = whole_line(bits, 120, observers=(0, 7, 14))
            res['beyond the printed cells: ' + fill] = {
                'opening blocks at sites 14, 7, 0': [opened.get(m, (None,))[0] for m in (14, 7, 0)],
                'ether intact to the west at each opening': [opened.get(m, (None, None))[1] for m in (14, 7, 0)],
                'first departure at or west of the centre (tick, sites)': first}
        out[name] = res
    return out


def strips():
    def evolve(cells24):
        z = cells24
        for _ in range(2):
            z = ((z << 1) | 1) ^ (z | (z >> 1))
            z = (z << 1) ^ (z | (z >> 1))
        return z & ((1 << 20) - 1)
    start = 0
    for i, c in enumerate((RING * 3)[:20]):
        if c == '1':
            start |= 1 << i
    level = {start}
    union = set()
    sizes = []
    shut_through = None
    first_open = None
    for b in range(0, 24):
        opened = [s for s in level if s & 63 == 0b110000 and (s >> 6) & 3 == 0]
        lost = [s for s in level if s & 63 != 0b110000]
        sizes.append(len(level))
        if opened or lost:
            first_open = (b, len(opened), len(lost))
            break
        shut_through = b
        union |= level
        level = {evolve(s | (f << 20)) for s in level for f in range(16)}
    return {'strip states at block boundaries 0, 1, ...': sizes,
            'every state shut, wall intact, through block': shut_through,
            'first block with an open state (block, open states, states without the wall)': first_open,
            'distinct strip states over the shut blocks': len(union)}


def molina(trials, seed):
    rng = random.Random(seed)
    col3 = ''.join(str(ETHER[t % 4][3]) for t in range(3, 19))
    col4 = ''.join(str(ETHER[t % 4][4]) for t in range(0, 16))
    checked = black_at_opening = white_before = drive_ok = 0
    for _ in range(trials):
        tail = [rng.getrandbits(1) for _ in range(700)]
        east_bits = [int(c) for c in RING * 2] + tail
        e = 0
        for i, b in enumerate(east_bits):
            e |= b << i
        kind, n = driven_first_opening(e, 40)
        if kind != 'open':
            continue
        checked += 1
        z = e
        site3 = []
        site4 = []
        for t in range(4 * n + 5):
            site3.append((z >> 2) & 1)
            site4.append((z >> 3) & 1)
            z = ((z << 1) | (1 if t % 2 == 0 else 0)) ^ (z | (z >> 1))
        if all(site4[4 * m + 4] == 0 for m in range(n)):
            white_before += 1
        if site4[4 * n + 4] == 1:
            black_at_opening += 1
        if all(site3[t] == ETHER[t % 4][3] for t in range(3, 4 * n + 4)):
            drive_ok += 1
    return {'ether column at site 3 from tick 3': col3, 'ether column at site 4 from tick 0': col4,
            'runs with an opening': checked,
            'site 3 follows its ether column from tick 3 through tick 4n+3': drive_ok,
            'site 4 white at ticks 4m+4 for every block m before the opening': white_before,
            'site 4 black at tick 4n+4 of the opening block': black_at_opening}


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'transfer':
        res = transfer(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == 'witness':
        res = witness()
    elif mode == 'strips':
        res = strips()
    elif mode == 'molina':
        res = molina(int(sys.argv[2]), int(sys.argv[3]))
    else:
        raise SystemExit(__doc__)
    print(json.dumps(res, indent=1))

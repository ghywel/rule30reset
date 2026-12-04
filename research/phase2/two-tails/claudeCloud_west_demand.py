#!/usr/bin/env python3
"""What the west asks for: eventually periodic wests beside an alternating centre, and how fast a west settles.

A west W(1), W(2), ... (W(k) is site -k) is valid when, with the centre black at even ticks and white at odd ticks,
column -1 is black at every even tick.  Cell W(c) decides column -1 at tick c-1, so each odd cell is forced by the
cells before it and each even cell is free: W(2s+2) carries kick sample s (the kick is the complement of column -1
at tick 2s+1).  Valid wests and kick words therefore match one to one, 2N cells to N samples.

  enum LMAX CHECK out.json    every valid west of the form  prefix (m cells) + pattern (p cells) repeated,
                              m + p <= LMAX, that stays valid for CHECK cells; with the kick word each demands
  settle out.json             for kick words  prefix + tail repeated  (tails 10, 00001, 001; random prefixes with no
                              two kicks in a row): the period p of the west and the cell M after which it holds
"""
import sys, json, time, random
import claudeCloud_two_tail_rows as rows

sys.setrecursionlimit(10000)


def prefix_xor(m, nbits):
    sh = 1
    while sh < nbits:
        m ^= m << sh
        sh <<= 1
    return m


def add_cell(c, w, e1, e2):
    """Diagonal of cell c (bits 0..c-1: sites -c, -c+1, ..., -1 at ticks 0, 1, ..., c-1) from W(c) = w and the
    diagonals e1, e2 of cells c-1 and c-2.  Returns None when column -1 would be white at an even tick."""
    if c == 1:
        e = w
    else:
        h1 = e1 | (((c - 1) % 2 == 0) << (c - 1))            # the centre at tick c-1
        h2 = e2 | (((c - 2) % 2 == 0) << (c - 2))            # the centre at tick c-2
        m = (h1 | h2) & ((1 << (c - 1)) - 1)
        e = (prefix_xor(m, c) << 1) & ((1 << c) - 1)
        if w:
            e ^= (1 << c) - 1
    if (c - 1) % 2 == 0 and not (e >> (c - 1)) & 1:
        return None
    return e


def kicks_of_west(w):
    """Independent check by plain rule 30 on the west half with the centre imposed.  w: string, character k-1 is
    site -k.  Returns (valid, kick samples)."""
    L = len(w)
    row = [int(c) for c in w[::-1]]
    u = []
    for t in range(L - 1):
        c = 1 if t % 2 == 0 else 0
        if t % 2 == 0:
            if row[-1] != 1:
                return False, u
        else:
            u.append(1 - row[-1])
        ext = row + [c]
        row = [ext[i - 1] ^ (ext[i] | ext[i + 1]) for i in range(1, len(ext) - 1)]
    return True, u


def enum(LMAX, CHECK, out):
    t0 = time.time()
    found = {}
    nodes = [0] * (LMAX + 1)

    def periodic(cells, e1, e2, p):
        c = len(cells)
        w = list(cells)
        a, b = e1, e2
        while c < CHECK:
            c += 1
            bit = w[c - 1 - p]
            e = add_cell(c, bit, a, b)
            if e is None:
                return None
            w.append(bit)
            a, b = e, a
        return w

    def dfs(cells, e1, e2):
        c = len(cells)
        nodes[c] += 1
        for p in range(1, c + 1):
            w = periodic(cells, e1, e2, p)
            if w is not None:
                key = ''.join(map(str, w))
                if key not in found:
                    found[key] = (c - p, p)
        if c == LMAX:
            return
        for bit in (0, 1):
            e = add_cell(c + 1, bit, e1, e2)
            if e is not None:
                cells.append(bit)
                dfs(cells, e, e1)
                cells.pop()

    dfs([], 0, 0)
    res = []
    for key, (m, p) in found.items():
        ok, u = kicks_of_west(key)
        assert ok, 'the plain replay rejects a west the fast test accepted'
        us = ''.join(map(str, u))
        kp = None
        for q in range(1, 65):
            last = max([i for i in range(len(us) - q) if us[i] != us[i + q]], default=-1)
            if last < len(us) // 2:
                kp = (q, last + 1)
                break
        pos = [i for i, ch in enumerate(us) if ch == '1']
        gaps = [b - a for a, b in zip(pos, pos[1:])]
        late = sorted(set(gaps[len(gaps) // 2:]))
        res.append({'m': m, 'p': p, 'prefix': key[:m], 'pattern': key[m:m + p],
                    'kick_period': kp[0] if kp else None, 'kick_preperiod': kp[1] if kp else None,
                    'late_gaps': late, 'kick': us,
                    'two_kicks_in_a_row': '11' in us})
    res.sort(key=lambda r: (r['m'] + r['p'], r['p'], r['prefix']))
    summary = {}
    for r in res:
        k = 'west period %d, kick period %s' % (r['p'], r['kick_period'])
        summary[k] = summary.get(k, 0) + 1
    json.dump({'mode': 'enum', 'LMAX': LMAX, 'CHECK': CHECK, 'valid_prefixes_per_length': nodes, 'count': len(res),
               'summary': summary, 'no_kick_period_found': sum(1 for r in res if r['kick_period'] is None),
               'all_late_gaps_3_or_5': sum(1 for r in res if r['late_gaps'] and set(r['late_gaps']) <= {3, 5}),
               'supplyable_so_far': sum(1 for r in res if not r['two_kicks_in_a_row']),
               'found': res, 'seconds': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)
    print('valid prefixes per length', nodes)
    print('eventually periodic valid wests:', len(res), ' %.0f s' % (time.time() - t0))
    for k in sorted(summary):
        print(' ', k, ':', summary[k])


def settle(out):
    random.seed(20261204)
    res = []
    for name, tail in (('10', (1, 0)), ('00001', (0, 0, 0, 0, 1)), ('001', (0, 0, 1))):
        for a in (16, 32, 64, 128, 256, 512):
            cells = 2 * (40 * a + 4000)
            for trial in range(12):
                pre = []
                while len(pre) < a:
                    pre.append(0 if (pre and pre[-1]) else random.randint(0, 1))
                if pre[-1] == 1 and tail[0] == 1:
                    pre[-1] = 0
                N = cells // 2
                k = pre + [tail[i % len(tail)] for i in range(N - a)]
                u = 0
                for s, b in enumerate(k):
                    if b:
                        u |= 1 << s
                w = rows.west_from_kicks(u, N)
                L = 2 * N
                got = None
                for p in range(1, 4001):
                    x = (w ^ (w >> p)) & ((1 << (L - p)) - 1)
                    if x.bit_length() <= L // 2:
                        got = (x.bit_length(), p)
                        break
                res.append({'tail': name, 'prefix_samples': a, 'trial': trial,
                            'west_period': got[1] if got else None, 'settles_at_cell': got[0] if got else None})
            sub = [r for r in res if r['tail'] == name and r['prefix_samples'] == a]
            print(name, a, 'periods', sorted(set(r['west_period'] for r in sub), key=lambda v: (v is None, v)),
                  'settling cell / prefix samples: %.2f .. %.2f' % (
                      min(r['settles_at_cell'] or 0 for r in sub) / a, max(r['settles_at_cell'] or 0 for r in sub) / a),
                  flush=True)
    json.dump({'mode': 'settle', 'rows': res}, open(out, 'w'), indent=1)


if __name__ == '__main__':
    if sys.argv[1] == 'enum':
        enum(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    else:
        settle(sys.argv[2])

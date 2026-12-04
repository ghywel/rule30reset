#!/usr/bin/env python3
"""The tree of kick words that some east can produce beside an alternating centre, by SAT.

Conventions as in claudeCloud_two_tail_rows.py (the kit's `u R`, black first): the centre is black at even ticks,
kick sample s is site 1 at tick 2s+1, and the first N samples depend on the east's cells 1..2N only.  A finite kick
word is realizable when some east produces it.  The SAT instance has one variable per cell (j, t), t < 2N,
1 <= j <= 2N - t, and the clauses of rule 30 with the centre as a constant; a word is tested by assuming its samples.
Every satisfiable answer is replayed: the east read from the model is run by plain rule 30 and its kick word compared.

  tree N [solver]      exact number of realizable kick words of each length n <= N (solver: cadical153, glucose4, ...)
  stage D A            the stretch-and-break test, first stage: for every realizable word w of length <= A and the
                       periodic tails 10 and 01, how far w + tail is realizable (to D samples), where the west of
                       w + tail settles into its period (cells M, period p), and the last sample e at which the
                       periodic stretch can be left; the excess is 2e - M - p
  side D pattern ...   along each rotation of each periodic pattern from sample 0: how deep it is realizable and at
                       which depths a side branch leaves
  supply D enum.json   for each kick word demanded by an eventually periodic west (the output of
                       claudeCloud_west_demand.py enum): to how many samples, up to D, some east supplies it
Output: one JSON file named in the last argument.
"""
import sys, json, time, hashlib
from pysat.solvers import Solver
import claudeCloud_two_tail_rows as rows


def build(N):
    T = 2 * N
    vid = {}
    n = 0
    for t in range(T):
        for j in range(1, T - t + 1):
            n += 1
            vid[(j, t)] = n
    cl = []
    for t in range(T - 1):
        for j in range(1, T - t):
            z, b, c = vid[(j, t + 1)], vid[(j, t)], vid[(j + 1, t)]
            if j == 1:
                a_const = 1 if t % 2 == 0 else 0
                for bv in (0, 1):
                    for cv in (0, 1):
                        zv = a_const ^ (bv | cv)
                        cl.append([(-b if bv else b), (-c if cv else c), (z if zv else -z)])
            else:
                a = vid[(j - 1, t)]
                for av in (0, 1):
                    for bv in (0, 1):
                        for cv in (0, 1):
                            zv = av ^ (bv | cv)
                            cl.append([(-a if av else a), (-b if bv else b), (-c if cv else c), (z if zv else -z)])
    return vid, n, cl


def kick_of_east(y, N):
    """Plain simulation, independent of the SAT clauses.  y: bit i = site i+1.  Returns N samples."""
    out = []
    for s in range(N):
        y = ((y << 1) | 1) ^ (y | (y >> 1))     # tick 2s -> 2s+1, centre black
        out.append(y & 1)
        y = (y << 1) ^ (y | (y >> 1))           # tick 2s+1 -> 2s+2, centre white
    return out


class Oracle:
    def __init__(self, N, solver='cadical153'):
        self.N = N
        vid, nv, cl = build(N)
        self.S = Solver(name=solver, bootstrap_with=cl)
        self.samp = [vid[(1, 2 * s + 1)] for s in range(N)]
        self.east = [vid[(j, 0)] for j in range(1, 2 * N + 1)]
        self.known = set()
        self.nsat = self.nuns = 0

    def realizable(self, w):
        """w: tuple of 0/1.  True when some east has kick word starting with w."""
        w = tuple(w)
        if w in self.known:
            return True
        ass = [(self.samp[i] if w[i] else -self.samp[i]) for i in range(len(w))]
        if not self.S.solve(assumptions=ass):
            self.nuns += 1
            return False
        self.nsat += 1
        model = self.S.get_model()
        y = 0
        for i, v in enumerate(self.east):
            if model[v - 1] > 0:
                y |= 1 << i
        full = tuple(kick_of_east(y, self.N))
        assert full[:len(w)] == w, 'the replay disagrees with the solver'
        for k in range(1, self.N + 1):
            self.known.add(full[:k])
        return True


def tree(N, solver, out):
    t0 = time.time()
    O = Oracle(N, solver)
    level = [()]
    counts = [1]
    levels = [level]
    for n in range(N):
        nxt = [w + (b,) for w in level for b in (0, 1) if O.realizable(w + (b,))]
        level = nxt
        levels.append(level)
        counts.append(len(level))
        print('n %d  words %d  sat %d unsat %d  %.0f s' % (n + 1, len(level), O.nsat, O.nuns, time.time() - t0), flush=True)
    # how many length-N words pass through each shorter word
    desc = []
    final = levels[N]
    for d in range(N + 1):
        c = {}
        for w in final:
            c[w[:d]] = c.get(w[:d], 0) + 1
        vals = list(c.values())
        desc.append({'depth': d, 'words': len(vals), 'least': min(vals), 'with_one': sum(1 for v in vals if v == 1)})
    digest = hashlib.sha256('\n'.join(''.join(map(str, w)) for w in sorted(final)).encode()).hexdigest()
    json.dump({'mode': 'tree', 'N': N, 'solver': solver, 'counts': counts, 'sat_calls': O.nsat, 'unsat_calls': O.nuns,
               'words_sha256': digest, 'descendants': desc, 'seconds': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)
    print('counts', counts)


def settle_of(prefix, tail, cells=8000, pmax=2000):
    """Where the west of the kick word prefix + tail^infinity settles into its period: (M, p), or None."""
    N = cells // 2
    k = list(prefix) + [tail[i % len(tail)] for i in range(N - len(prefix))]
    u = 0
    for s, b in enumerate(k):
        if b:
            u |= 1 << s
    w = rows.west_from_kicks(u, N)
    L = 2 * N
    for p in range(1, pmax + 1):
        x = (w ^ (w >> p)) & ((1 << (L - p)) - 1)
        if x.bit_length() <= L // 2:
            return x.bit_length(), p
    return None


def stage(D, A, out):
    t0 = time.time()
    O = Oracle(D)
    level = [()]
    table = []
    for a in range(A + 1):
        if a:
            level = [w + (b,) for w in level for b in (0, 1) if O.realizable(w + (b,))]
        for w in level:
            best = None
            for tail in ((1, 0), (0, 1)):
                full = list(w) + [tail[i % 2] for i in range(D - a)]
                deep = a
                while deep < D and O.realizable(full[:deep + 1]):
                    deep += 1
                if deep <= a + 1:
                    continue
                M, p = settle_of(w, tail)
                last = None
                for e in range(deep - 1, a - 1, -1):
                    if O.realizable(full[:e] + [1 - full[e]]):
                        last = e
                        break
                rec = {'prefix': ''.join(map(str, w)), 'tail': ''.join(map(str, tail)), 'realizable_to': deep,
                       'west_settles_at_cell': M, 'west_period': p, 'last_break_sample': last,
                       'excess': None if last is None else 2 * last - M - p}
                table.append(rec)
                if rec['excess'] is not None and (best is None or rec['excess'] > best):
                    best = rec['excess']
            print('a %d  w %s  best excess %s  %.0f s' % (a, ''.join(map(str, w)), best, time.time() - t0), flush=True)
    by_depth = []
    for a in range(A + 1):
        recs = [r for r in table if len(r['prefix']) == a]
        words = sorted(set(r['prefix'] for r in recs))
        full_depth = sorted(set(r['prefix'] for r in recs if r['realizable_to'] == D))
        positive = sorted(set(r['prefix'] for r in recs if r['excess'] is not None and r['excess'] > 0))
        by_depth.append({'a': a, 'words_with_a_periodic_continuation': len(words), 'reaching_depth_D': len(full_depth),
                         'with_positive_excess': len(positive),
                         'largest_excess': max([r['excess'] for r in recs if r['excess'] is not None], default=None)})
    good = set(r['prefix'] for r in table if r['excess'] is not None and r['excess'] > 0 and r['realizable_to'] == D)
    every = set(r['prefix'] for r in table) | good
    level = [()]
    allwords = [level]
    for a in range(A):
        level = [w + (b,) for w in level for b in (0, 1) if O.realizable(w + (b,))]
        allwords.append(level)
    for a in range(A + 1):
        words = [''.join(map(str, w)) for w in allwords[a]]
        by_depth[a]['realizable_words'] = len(words)
        by_depth[a]['good_within_two_more_samples'] = sum(
            1 for w in words if any(g.startswith(w) and len(g) <= len(w) + 2 for g in good)) if a + 2 <= A else None
    json.dump({'mode': 'stage', 'D': D, 'A': A, 'by_depth': by_depth, 'table': table, 'sat_calls': O.nsat,
               'unsat_calls': O.nuns, 'seconds': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)
    for r in by_depth:
        print(r)


def side(D, patterns, out):
    t0 = time.time()
    O = Oracle(D)
    res = []
    for per in patterns:
        for rot in range(len(per)):
            p = per[rot:] + per[:rot]
            full = [int(c) for c in (p * (D // len(p) + 1))[:D]]
            deep = 0
            while deep < D and O.realizable(full[:deep + 1]):
                deep += 1
            sides = [n for n in range(deep) if O.realizable(full[:n] + [1 - full[n]])]
            res.append({'pattern': per, 'rotation': rot, 'realizable_to': deep, 'side_branches': sides})
            print(per, rot, 'realizable to', deep, 'side branches at', len(sides), 'depths, last', sides[-5:],
                  '%.0f s' % (time.time() - t0), flush=True)
    json.dump({'mode': 'side', 'D': D, 'results': res, 'sat_calls': O.nsat, 'unsat_calls': O.nuns,
               'seconds': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)


def supply(D, enum_file, out):
    t0 = time.time()
    O = Oracle(D)
    found = json.load(open(enum_file))['found']
    res = []
    for r in found:
        k = [int(c) for c in r['kick'][:D]]
        deep = 0
        while deep < len(k) and O.realizable(k[:deep + 1]):
            deep += 1
        res.append({'m': r['m'], 'p': r['p'], 'prefix': r['prefix'], 'pattern': r['pattern'],
                    'kick_period': r['kick_period'], 'late_gaps': r['late_gaps'], 'supplied_to': deep,
                    'tested_to': len(k)})
    full = [r for r in res if r['supplied_to'] == r['tested_to']]
    summary = {}
    for r in full:
        key = 'west period %d, kick period %s, late gaps %s' % (r['p'], r['kick_period'], r['late_gaps'])
        summary[key] = summary.get(key, 0) + 1
    json.dump({'mode': 'supply', 'D': D, 'demands': len(res), 'supplied_to_full_depth': len(full),
               'supplied_summary': summary, 'rows': res, 'seconds': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)
    print('demands', len(res), 'supplied to the full depth tested:', len(full))
    for key in sorted(summary):
        print(' ', key, ':', summary[key])


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'tree':
        tree(int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 4 else 'cadical153', sys.argv[-1])
    elif mode == 'stage':
        stage(int(sys.argv[2]), int(sys.argv[3]), sys.argv[-1])
    elif mode == 'supply':
        supply(int(sys.argv[2]), sys.argv[3], sys.argv[-1])
    elif mode == 'side':
        side(int(sys.argv[2]), sys.argv[3:-1], sys.argv[-1])

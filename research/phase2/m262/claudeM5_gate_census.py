"""claudeM5 (M262): the +1 gate and the east black run on the single seed.

For every maximal centre white run [a, a + q) up to tick T, the gate g is the first u < q with site 1 black at a + u
(q if none). r is the length of the horizontal black run east of the centre, from site 1, at the preceding black
tick a - 1. Checks the control C1 (g in {r, r + 1}, and g <= 1 when r = 0, whenever the run shows the gate) and
reports P1-P3 of README.md.
Usage: python3 -I claudeM5_gate_census.py T
"""
import sys
from collections import Counter

def main():
    T = int(sys.argv[1])
    W = 2 * T + 5
    c = T + 2
    mask = (1 << W) - 1
    row = 1 << c                       # bit i is site i - c
    R = 64                             # east window, sites 1..R
    centre, east = [], []
    for t in range(T + 1):
        centre.append((row >> c) & 1)
        east.append((row >> (c + 1)) & ((1 << R) - 1))
        row = ((row << 1) ^ (row | (row >> 1))) & mask    # new[i] = old[i-1] xor (old[i] or old[i+1])
    def run_from_site1(bits):
        r = 0
        while r < R and (bits >> r) & 1:
            r += 1
        return r
    runs, c1_bad, black_end_r = [], 0, Counter()
    t = 1
    while t <= T:
        if centre[t] == 1:
            t += 1
            continue
        a = t
        while t <= T and centre[t] == 0:
            t += 1
        q = t - a
        if t > T:
            break                      # run reaches the horizon
        g = next((u for u in range(q) if east[a + u] & 1), q)
        r = run_from_site1(east[a - 1]) if centre[a - 1] == 1 else None
        runs.append((a, q, g, r))
        if r is not None:
            black_end_r[r] += 1
            if g < q:                  # the gate shows inside the run
                ok = (g <= 1) if r == 0 else (g in (r, r + 1))
                if not ok:
                    c1_bad += 1
            elif not (q <= (r + 1 if r else 1)):
                c1_bad += 1            # no gate although the black cell should have arrived
    long4 = [x for x in runs if x[1] >= 4]
    early3 = sum(1 for x in long4 if x[2] <= 2)
    late10 = [x for x in runs if x[1] >= 10 and x[2] > x[1] - 9]
    print(f'T={T}: {len(runs)} maximal centre white runs; longest q = {max(x[1] for x in runs)}')
    print(f'C1 control failures: {c1_bad}')
    print(f'P1: runs with q >= 4: {len(long4)}; gate within first 3 ticks: {early3} ({100*early3/len(long4):.1f}%)')
    print(f'P2: east black run r at run starts: max {max(black_end_r)}; distribution {dict(sorted(black_end_r.items()))}')
    print(f'P3: runs with q >= 10: {sum(1 for x in runs if x[1] >= 10)}; with late gate g > q - 9: {len(late10)}; examples {late10[:5]}')
    gq = Counter((x[1], x[2]) for x in runs if x[1] >= 6)
    print('gate by run length (q, g): count, for q >= 6:', dict(sorted(gq.items())))

if __name__ == '__main__':
    main()

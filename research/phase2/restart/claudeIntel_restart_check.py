"""Independent check of claudeIntel_restart_census.cpp (N49) on full-width rows, with Python integers.

For every black age T < N: the prescribed west from the whole actual east (no window), its first difference D from
the actual west, the first break d of the alternation read from the centre column, and the west's own white-wall
failure q. Prints the census's lines for comparison.

usage: python -I claudeIntel_restart_check.py LOG2_TICKS [CENSUS_OUTPUT]
"""
import sys

def main():
    lg = int(sys.argv[1]); N = 1 << lg
    TOT = N + 70; W = TOT + 8
    x = 1 << W; rows = []
    for _ in range(TOT + 1):
        rows.append(x)
        x = ((x << 1) ^ (x | (x >> 1))) & ((1 << (2 * W + 2)) - 1)   # bit i is the cell at p = i - W... see cell()
    # x << 1 moves the cell at p-1 onto p, so bit index grows eastward
    cell = lambda t, p: (rows[t] >> (W + p)) & 1
    assert ''.join(str(cell(t, 0)) for t in range(24)) == '110111001100010110010011'
    hist = {}; disagree = 0; odd = even = 0; viol = 0; excess = {}; exsum = 0
    maxd = (0, -1); maxq = (0, -1); restarts = 0
    for T in range(N):
        if not cell(T, 0):
            continue
        restarts += 1
        K = 62
        # the east as an integer, bit i = cell(T, 1+i); it holds every black cell east of the centre
        e = rows[T] >> (W + 1)
        tau = []
        for j in range(K):
            hj = 1 if j % 2 == 0 else 0
            tau.append(1 if hj else 1 ^ (e & 1))
            e = ((e << 1) | hj) ^ (e | (e >> 1))
        parent = [1 if j % 2 == 0 else 0 for j in range(K)]
        cur = tau[:]
        D = 57
        for k in range(1, 57):
            if cur[0] != cell(T, -k):
                D = k; break
            nxt = [cur[s + 1] ^ (cur[s] | parent[s]) for s in range(len(cur) - 1)]
            parent, cur = cur[:len(nxt)], nxt
        d = 65
        for j in range(1, 65):
            if cell(T + j, 0) != (1 if j % 2 == 0 else 0):
                d = j; break
        # the whole west beside a white wall: bit i = depth i+1
        y = 0
        for i in range(T + 2):
            y |= cell(T, -1 - i) << i
        q = 102
        for s in range(101):
            if s % 2 == 0 and not (y & 1):
                q = s; break
            y = (y >> 1) ^ (y | (y << 1))
        if (D != d) if d <= 56 else (D != 57): disagree += 1
        hist[d] = hist.get(d, 0) + 1
        if d > maxd[0]: maxd = (d, T)
        if q > maxq[0]: maxq = (q, T)
        if d % 2: 
            odd += 1
            if q != d - 1: viol += 1
        else:
            even += 1
            if q < d or q % 2: viol += 1
            else:
                g = (q - d) // 2; excess[g] = excess.get(g, 0) + 1; exsum += q - d
    out = ["restarts %d" % restarts, "spatial_vs_temporal_disagreements %d" % disagree,
           "hist_d " + ' '.join("%d:%d" % kv for kv in sorted(hist.items())),
           "odd_d_breaks %d even_d_breaks %d" % (odd, even), "q_relation_violations %d" % viol,
           "excess_hist_(q-d)/2 " + ' '.join("%d:%d" % kv for kv in sorted(excess.items())),
           "excess_sum %d" % exsum, "max_d %d at T %d" % maxd, "max_q %d at T %d" % maxq]
    print('\n'.join(out))
    if len(sys.argv) > 2:
        theirs = [l.rstrip('\n') for l in open(sys.argv[2]) if not l.startswith('#') and not l.startswith('shell_max_d')]
        print("AGREES with the census output" if theirs == out else "DIFFERS from the census output")

if __name__ == '__main__':
    main()

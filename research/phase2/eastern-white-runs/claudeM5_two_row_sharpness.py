"""claudeM5: sharpness of the constants in `EasternRuns.patch_from_distant_white`, on the single seed.

For maximal white runs (site m, start a, length L) up to tick T and radii r <= m:
  * budget: with L = m + 3r + 1, one tick short, do both rows fail (row a not white on [-r, r], row a + 2r + 1 not
    the checkerboard)?
  * row: with L >= m + 3r + 2, how often is row a + 2r + 1 the first checkerboard row after a failing row a, that
    is, row a + 2r is not yet the checkerboard on [-r, r]?
  * every row: with L >= m + r + 1, list the rows a + u (u + m + r < L) on which the window is neither white nor the
    checkerboard. `EasternRunsGeneral.band` says they lie within a span of at most 2r + 1 rows (the rows on which the
    western front crosses the window). They need not be consecutive: the front can sit where the checkerboard
    is black.
  * parity: the budget failures by r and the parity of m - r; and `two_rows_odd` (r >= 1, m - r odd: row a or row
    a + 2r) at its budget m + 3r + 1 and one tick short.
  * band_exact: with the gate time l at site m + 1, every row a + u (u + m + r < L, r >= 1) is white on the window
    exactly when u + m + r <= l, and the checkerboard exactly when s + 2 <= m - r, or s + 1 = m - r with m - r odd, or
    s = m - r with m - r even, where s = max(l - u, 0).
Usage: python3 -I claudeM5_two_row_sharpness.py T SITES
"""
import sys

def rows(T):
    width = 2 * T + 3
    row = [0] * width
    c = T + 1
    row[c] = 1
    out = [row[:]]
    for _ in range(T):
        new = [0] * width
        for i in range(1, width - 1):
            new[i] = row[i - 1] ^ (row[i] | row[i + 1])
        row = new
        out.append(row)
    return out, c

def main():
    T, S = int(sys.argv[1]), int(sys.argv[2])
    R, c = rows(T)
    ticks = len(R)
    white = lambda t, r: all(R[t][c + i] == 0 for i in range(-r, r + 1))
    stripe = lambda t, r, m: all(R[t][c + i] == (m - i) % 2 for i in range(-r, r + 1))
    short_cases = short_fail = 0
    needed = covered = 0
    blocks, widest, span_ok = 0, 0, True
    short_by, odd_ok, odd_short = {}, {}, {}
    exact_rows = exact_bad = 0
    examples = []
    for m in range(0, S + 1):
        t = 0
        while t < ticks:
            if R[t][c + m] != 0:
                t += 1; continue
            a = t
            while t < ticks and R[t][c + m] == 0:
                t += 1
            L = t - a
            if t >= ticks or a == 0:
                continue
            l = next((u for u in range(L) if R[a + u][c + m + 1] == 1), L)
            for r in range(0, m + 1):
                p = (m - r) % 2
                if L == m + 3 * r + 1 and not white(a, r) and not stripe(a + 2 * r + 1, r, m):
                    short_by[(r if r < 1 else 1, p)] = short_by.get((r if r < 1 else 1, p), 0) + 1
                if r >= 1 and p == 1 and L >= m + 3 * r + 1:
                    ok = white(a, r) or stripe(a + 2 * r, r, m)
                    odd_ok[ok] = odd_ok.get(ok, 0) + 1
                if r >= 1 and p == 1 and L == m + 3 * r and not white(a, r) and not stripe(a + 2 * r, r, m):
                    odd_short[r] = odd_short.get(r, 0) + 1
                if r >= 1:
                    for u in range(0, L - m - r):
                        sx = max(l - u, 0)
                        pw = u + m + r <= l
                        ps = sx + 2 <= m - r or (sx + 1 == m - r and p == 1) or (sx == m - r and p == 0)
                        exact_rows += 1
                        if white(a + u, r) != pw or stripe(a + u, r, m) != ps:
                            exact_bad += 1
                if L == m + 3 * r + 1 and a + 2 * r + 1 < ticks:
                    short_cases += 1
                    if not white(a, r) and not stripe(a + 2 * r + 1, r, m):
                        short_fail += 1
                        if len(examples) < 3: examples.append((m, a, L, r))
                if L >= m + 3 * r + 2:
                    covered += 1
                    if not white(a, r) and not stripe(a + 2 * r, r, m):
                        needed += 1
                if L >= m + r + 1:
                    bad = [u for u in range(0, L - m - r) if not white(a + u, r) and not stripe(a + u, r, m)]
                    if bad:
                        blocks += 1
                        span = bad[-1] - bad[0] + 1
                        widest = max(widest, span - (2 * r + 1))
                        if span > 2 * r + 1:
                            span_ok = False
    print(f'T={T}, sites 0..{S}')
    print(f'  budget one tick short (L = m + 3r + 1): {short_cases} cases, both rows fail in {short_fail}; examples (m, a, L, r) {examples}')
    print(f'  with the budget: {covered} cases, row a + 2r + 1 needed (row a fails and row a + 2r is not the checkerboard) in {needed}')
    print(f'  every row: {blocks} windows with uncertified rows; uncertified rows always within a span of 2r + 1: {span_ok}; widest span minus (2r + 1): {widest}')
    print(f'  budget failures by (r = 0 or r >= 1, parity of m - r): {dict(sorted(short_by.items()))}')
    print(f'  two_rows_odd at its budget: certified {odd_ok}; one tick short, both rows fail by r: {dict(sorted(odd_short.items()))}')
    print(f'  band_exact rule: {exact_rows} rows, {exact_bad} mismatches')

if __name__ == '__main__':
    main()

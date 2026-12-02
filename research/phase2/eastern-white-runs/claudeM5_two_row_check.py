"""claudeM5: a control for `EasternRuns.patch_from_distant_white` on the single seed.

For every maximal white run at a site m >= 0 (consecutive ticks a .. a+L-1 white at m) up to tick T, and every r <= m
with L >= m + 3r + 2, check the two-row alternative: row a is white on [-r, r], or row a + 2r + 1 equals the
checkerboard black exactly where m - i is odd. Lean proves it for every run; this is an independent control, and
it records which row certifies, and the largest surplus L - m seen.
Usage: python3 -I claudeM5_two_row_check.py T SITES
"""
import sys

def rows(T):
    width = 2 * T + 3
    row = [0] * width
    c = T + 1
    row[c] = 1
    out = [row[:]]
    for _ in range(T):  # the array holds the whole light cone through tick T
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
    tested = first = second = 0
    best = (-10**9, None)
    for m in range(0, S + 1):
        t = 0
        while t < ticks:
            if R[t][c + m] == 0:
                a = t
                while t < ticks and R[t][c + m] == 0:
                    t += 1
                L = t - a
                if t >= ticks:
                    break  # the run may continue past the window
                if a >= 1 and R[a - 1][c + m] == 0:
                    continue
                if L - m > best[0]:
                    best = (L - m, (m, a, L))
                r = 0
                while r <= m and L >= m + 3 * r + 2:
                    if a + 2 * r + 1 >= ticks:
                        break
                    white = all(R[a][c + i] == 0 for i in range(-r, r + 1))
                    stripe = all(R[a + 2 * r + 1][c + i] == ((m - i) % 2) for i in range(-r, r + 1))
                    assert white or stripe, (m, a, L, r)
                    tested += 1
                    first += white
                    second += (not white) and stripe
                    r += 1
            else:
                t += 1
    print(f'T={T}, sites 0..{S}: {tested} (run, r) cases checked, all pass; row a white in {first}, '
          f'checkerboard row only in {second}; largest surplus L - m = {best[0]} at (m, a, L) = {best[1]}')

if __name__ == '__main__':
    main()

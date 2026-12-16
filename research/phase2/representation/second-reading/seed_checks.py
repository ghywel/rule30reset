# claudeM5: exact checks on the single seed for the second reading O(t) = bit t of X_t (binary),
# the white-run law east of a column, and decoding column i+1 from column i and the run parity.
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
rows = [[1]]  # row t covers sites -t..t, index j+t
for t in range(N + 2):
    r = rows[-1]; w = len(r)
    get = lambda j: r[j] if 0 <= j < w else 0
    rows.append([get(j - 2) ^ (get(j - 1) | get(j)) for j in range(w + 2)])
def cell(t, x):
    j = x + t
    return rows[t][j] if 0 <= j < len(rows[t]) else 0
def X(t):  # base -2 reading from the right edge: digit k = cell(t, t-k)
    return sum(cell(t, t - k) * (-2) ** k for k in range(2 * t + 1))
def first_black_east(t, i):  # least k >= 1 with cell(t, i+k) = 1, or None
    for k in range(1, t - i + 1):
        if cell(t, i + k): return k
    return None
bad = 0
# 1. O_i(t) = bit (t-i) of X_t equals cell(t,i) xor parity of depth of first black east of i.
for t in range(1, N + 1):
    x = X(t)
    assert x > 0
    for i in range(-t, t):
        f = first_black_east(t, i)
        if f is None: continue
        O = (x >> (t - i)) & 1
        pi = (t - i - f) % 2
        if O != cell(t, i) ^ pi: bad += 1
    if t > 600: break   # the all-sites check is quadratic; centre-only below goes further
print('O = c xor pi at every site with a black east, t <= 600:', 'ok' if bad == 0 else f'{bad} failures')
bad = 0
for t in range(1, N + 1):
    f = first_black_east(t, 0)
    if ((X(t) >> t) & 1) != cell(t, 0) ^ ((t - f) % 2): bad += 1
print(f'centre, t <= {N}:', 'ok' if bad == 0 else f'{bad} failures')
# 2. White-run law east of column i: l = f - 1.
bad = 0; checked = 0
for i in range(-40, 41):
    for t in range(max(1, i + 2), N):
        f0, f1 = first_black_east(t, i), first_black_east(t + 1, i)
        if f0 is None or f1 is None: continue
        l0, l1, c = f0 - 1, f1 - 1, cell(t, i)
        if c == 0: ok = (l1 == max(l0 - 1, 0))
        else: ok = (l1 == 0) if l0 >= 2 else (l1 == 1) if l0 == 1 else (l1 >= 1)
        checked += 1; bad += (not ok)
print(f'white-run law, sites -40..40, t < {N}: {checked} steps,', 'ok' if bad == 0 else f'{bad} failures')
# 3. Decoding: z(t) = [cell(t,i+1) = 1] from c and p = l mod 2 by the backward rule.
bad = 0; checked = 0
for i in range(-40, 41):
    T0 = max(1, i + 2)
    c = {t: cell(t, i) for t in range(T0, N + 1)}
    p = {t: (first_black_east(t, i) - 1) % 2 for t in range(T0, N + 1)}
    z = {}
    for t in range(N - 1, T0 - 1, -1):
        if c[t] == 0: z[t] = int(p[t] == p[t + 1])
        elif p[t] == 1: z[t] = 0
        elif t + 1 in z: z[t] = 1 - z[t + 1]
        else: continue
        checked += 1; bad += (z[t] != cell(t, i + 1))
print(f'decoding column i+1 from (column i, run parity), sites -40..40: {checked} ticks,', 'ok' if bad == 0 else f'{bad} failures')

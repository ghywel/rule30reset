# d(k): first depth d >= 1 with cell(2^k, 2^k - d) black, single seed; and the first dyadic ray flips of the centre.
import time
T = 1 << 18; t0 = time.time()
r = 1; rows_needed = {1 << k for k in range(19)}; dk = {}
cen = []
for t in range(T + 1):
    # row t: bit i is cell (t, i - t)
    cen.append(r >> t & 1)
    if t in rows_needed:
        k = t.bit_length() - 1
        # cell(t, t - d) is bit 2t - d
        d = 1
        while not (r >> (2 * t - d) & 1): d += 1
        dk[k] = d
    r = (r << 2) ^ ((r << 1) | r)
print('d(k):', dk, f'({time.time()-t0:.0f} s)')
print('d(k)/2^k:', {k: round(v / 2 ** k, 4) for k, v in dk.items()})
for k in range(1, 18):
    lo = 1 << (k - 1)
    f = next((x for x in range(lo, T - (1 << k)) if cen[x] != cen[x + (1 << k)]), None)
    print(k, 'first r >= 2^(k-1) with c(r) != c(r+2^k):', f, ' needs centre to', f + (1 << k) if f else None)

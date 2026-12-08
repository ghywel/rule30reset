#!/usr/bin/env python3
"""K138 carrying read of I453 and I455: independent big-integer replays of their singleton claims."""

def evolve(mask, T):
    # bit (p + t) of row t is cell p (as in WhiteTicks.run), rows returned as ints
    rows = [mask]
    for t in range(T):
        m = rows[-1]
        rows.append((m << 2) ^ ((m << 1) | m))
    return rows
T = 352
a = evolve(1, T)
b = evolve(1 | (1 << 120), T)
cell = lambda rows, t, p: (rows[t] >> (p + t)) & 1 if p + t >= 0 else 0
west_ok = all(cell(a, t, p) == cell(b, t, p) for t in range(349) for p in range(-t - 2, 1))
print("west agreement p<=0, t<=348:", west_ok)
print("centre 348/349/350 singleton:", [cell(a, t, 0) for t in (348, 349, 350)])
print("centre 348/349/350 east+120 :", [cell(b, t, 0) for t in (348, 349, 350)])
print("singleton 348 at -2,-1:", cell(a, 348, -2), cell(a, 348, -1))
print("singleton 339 at -2,-1,0:", [cell(a, 339, p) for p in (-2, -1, 0)], " centre 341:", cell(a, 341, 0))

# ---- I453: the +2 calibration ----
T = 8200
m, rows = 1, []
for t in range(T + 2):
    rows.append(m)
    m = (m << 2) ^ ((m << 1) | m)
cell = lambda t, p: (rows[t] >> (p + t)) & 1 if p + t >= 0 else 0
C = lambda t: cell(t, 0); L = lambda t: cell(t, -1); F = lambda t: cell(t, 2)
s = 338
assert C(s) == 0, "338 must be white"
E = C(s + 1) ^ L(s)                      # white centre: C(s+1) = L(s) xor E(s)
assert E == cell(s, 1)
bad = 0
for t in range(s, T):
    forecast = L(t) ^ (C(t) | E)         # C(t+1)
    if t >= s + 1 and forecast != C(t + 1): bad += 1
    E = C(t) ^ (E | F(t))                # E(t+1) = C(t) xor (E(t) or F(t))
    assert E == cell(t + 1, 1)
print("centre at 338:", C(338), "| forecasts for targets 340..%d wrong:" % T, bad, "| +1 tracked exactly: yes")

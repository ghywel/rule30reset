"""Draw one flip of site 0 on a fair row, its record and the kit's healing frontier (claudeCloud, K136).

usage: draw_frontier.py OUT.png [SEED] [TICKS]
The row is the first fair row drawn from Python's random.Random(SEED); it was not selected.
"""
import sys, random
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

out = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1; T = int(sys.argv[3]) if len(sys.argv) > 3 else 48
W = 4 * T + 8; off = 2 * T + 4                      # ring index i <-> site i - off
rng = random.Random(seed)
x = np.array([rng.getrandbits(1) for _ in range(W)], dtype=np.uint8)
y = x.copy(); y[off] ^= 1
def step(r):
    return np.roll(r, 1) ^ (r | np.roll(r, -1))
west, east = -T - 2, T // 2 + 6
cols = np.arange(west, east + 1)
bg = np.zeros((T + 1, len(cols)), dtype=np.uint8); df = np.zeros_like(bg)
K = -1; front = []; record = []; R = 0
for t in range(T + 1):
    bg[t] = x[cols + off]; d = (x ^ y)[cols + off]; df[t] = d
    sites = cols[d == 1]
    R = max(R, -int(sites.min())) if len(sites) else R
    record.append(R); front.append(K - t + 1)
    if t < T:
        if x[K - t + off]:                          # the frontier reads cell (t, K - t)
            K += 1
        x = step(x); y = step(y)
B = [f + t for t, f in enumerate(front)]            # black reads so far
assert all(record[t] + B[t] <= t for t in range(T + 1))
surface, ink, muted = "#fcfcfb", "#0b0b0b", "#52514e"
img = np.full(bg.shape + (3,), 0xfc / 255.0)
img[bg == 1] = np.array([0xd2, 0xd1, 0xcc]) / 255.0  # background black cells, recessive
img[df == 1] = np.array([0xeb, 0x68, 0x34]) / 255.0  # cells where the two histories differ
fig, ax = plt.subplots(figsize=(8.2, 5.6), dpi=150, facecolor=surface)
ax.set_facecolor(surface)
ax.imshow(img, extent=(west - 0.5, east + 0.5, T + 0.5, -0.5), aspect="auto", interpolation="nearest")
ts = np.arange(T + 1)
ax.step([f - 0.5 for f in front], ts, where="mid", color="#2a78d6", lw=2, label="healing frontier K(t) − t + 1 (kit)")
ax.step([-r - 0.5 for r in record], ts, where="mid", color="#008300", lw=2, label="the flip's record −R(t)")
ax.plot([0, -T], [0, T], color=muted, lw=1, ls=(0, (2, 3)), label="light speed")
ax.set_xlim(west - 0.5, east + 0.5); ax.set_ylim(T + 0.5, -0.5)
ax.set_xlabel("site", color=ink); ax.set_ylabel("tick", color=ink)
for s in ax.spines.values(): s.set_color(muted)
ax.tick_params(colors=muted)
ax.set_title(f"One flip at site 0; orange cells are where the two histories differ.\n"
             f"After {T} ticks: record R = {record[-1]}, black frontier reads B = {B[-1]}, "
             f"R + B = {record[-1] + B[-1]} ≤ {T}", fontsize=9.5, color=ink, loc="left")
ax.legend(loc="lower left", fontsize=8.5, frameon=True, framealpha=1, facecolor=surface, edgecolor=muted)
fig.tight_layout(); fig.savefig(out, facecolor=surface)
print("record", record[-1], "B", B[-1], "T", T)

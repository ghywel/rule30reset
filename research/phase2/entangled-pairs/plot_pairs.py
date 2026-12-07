"""Plot the reported synchronous seven-phase witness and the gap/duration tradeoff."""
import json
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib import ticker
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT/"wide-frontiers.json").read_text())
hit = next(r for r in data if r["kind"] == "singleton" and r["gap"] == 262108)
fig = plt.figure(figsize=(10.4, 6.8), layout="constrained")
grid = fig.add_gridspec(2, 1, height_ratios=[1, 2])
ax = fig.add_subplot(grid[0])
ax.set_title("Two columns 262,108 sites apart disagree once every seven ticks",
             loc="left", weight="bold", fontsize=14, pad=14)
mask = [int(a != b) for a,b in zip(hit["left"],hit["right"])]
for row, sequence in enumerate((hit["left"], hit["right"], mask)):
    for col, bit in enumerate(map(int, sequence)):
        colour = ("#ad451a" if row == 2 else "#253446") if bit else "#f2f3f2"
        ax.add_patch(Rectangle((col-.48, row-.39), .96, .78, facecolor=colour,
                               edgecolor="#c3c7c6", linewidth=.4))
ax.set_xlim(-.6,31.6)
ax.set_ylim(2.6,-.6)
ax.set_yticks([0,1,2], ["Site −131,044", "Site +131,064", "Disagreement"])
ax.set_xticks([0,7,14,21,28], [f"{hit['start']+u:,}" for u in (0,7,14,21,28)])
ax.set_xlabel("Singleton age (simultaneous observations)")
ax.tick_params(length=0)
for spine in ax.spines.values():
    spine.set_visible(False)

chart = fig.add_subplot(grid[1])
chart.set_title("Longest seven-phase match at or beyond a given gap",
                loc="left", weight="bold", fontsize=14, pad=9)
for kind,label,colour in (("singleton","Single seed","#276a62"),
                          ("fair","Fair initial row","#9a511f"),("iid","Independent spacetime bits","#63778b")):
    points=sorted((r["gap"],r["length"]) for r in data
                  if r["kind"]==kind and r["region"]=="all" and r["period"]==7)
    xs,ys=zip(*points)
    chart.step([0,*xs], [ys[0],*ys], where="pre", label=label, color=colour, lw=2)
    chart.scatter(xs,ys,s=12,color=colour)
chart.grid(axis="y", color="#dddddd", lw=.6)
chart.set_axisbelow(True)
chart.spines[["top","right"]].set_visible(False)
chart.set_xlim(0,265000)
chart.xaxis.set_major_formatter(ticker.StrMethodFormatter("{x:,.0f}"))
chart.set_xlabel("Minimum distance between the two fixed columns (cells)")
chart.set_ylabel("Longest duration (ticks)")
chart.legend(frameon=False,loc="lower left")
fig.savefig(ROOT/"pair-rhythms.png", dpi=160, bbox_inches="tight")

#!/usr/bin/env python3
"""Redraw the census picture of analyse.py with two presentation fixes, made after the run (K139).

Usage: python3 census_figure.py RUNDIR FIGDIR

analyse.py (frozen in K138) printed the p-values to two places in the legend, so its black
p = 0.007 read as 0.01, and its two 'longest' labels overlapped. This copy of its census figure
prints three places and places the labels apart. The numbers are analyse.py's own: the same
census file and the same chi-square function.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyse import BLUE, INK, INK2, ORANGE, SURFACE, chi2_geometric, read_tsv  # noqa: E402


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(1)
    rundir, figdir = sys.argv[1], sys.argv[2]
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    plt.rcParams.update({"svg.hashsalt": "k139", "font.size": 10, "axes.edgecolor": INK2,
                         "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
                         "figure.facecolor": SURFACE, "axes.facecolor": SURFACE})
    os.makedirs(figdir, exist_ok=True)
    rows = read_tsv(os.path.join(rundir, "S-census.tsv"))
    census = {}
    for col in ("black", "white"):
        counts = {int(r["length"]): int(r[col + "_runs"]) for r in rows if int(r[col + "_runs"])}
        R, K, chi, df, p = chi2_geometric(counts)
        census[col] = (counts, R, p)

    fig, ax = plt.subplots(figsize=(7.6, 4.4))
    R = census["black"][1]
    kmax = max(max(census["black"][0]), max(census["white"][0]))
    kk = np.arange(1, kmax + 2)
    ax.plot(kk, R * 2.0 ** -kk, color=INK2, lw=1, alpha=0.6, label=f"coin-toss law R·2^-k, R = {R:,}")
    place = {"black": ((7, 0), "left", "center"), "white": ((-7, -10), "right", "top")}
    for col, colr, face in (("black", BLUE, BLUE), ("white", ORANGE, "none")):
        counts = census[col][0]
        ks = sorted(counts)
        ax.plot(ks, [counts[k] for k in ks], "o", ms=6, color=colr, mfc=face, mew=1.4,
                label=f"{col} runs (chi-square p = {census[col][2]:.3f})")
        off, ha, va = place[col]
        ax.annotate(f"longest {col}: {ks[-1]}", (ks[-1], counts[ks[-1]]), xytext=off,
                    textcoords="offset points", color=INK2, ha=ha, va=va, fontsize=8)
    ax.set_yscale("log")
    ax.set_xlabel("run length at the centre (ticks)")
    ax.set_ylabel("number of maximal runs")
    ax.grid(True, which="major", color="#e4e3df", lw=0.6)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.legend(frameon=False, loc="upper right")
    ax.set_title("The single cell's centre column to tick 2^24: runs of each length, with the coin-toss law",
                 loc="left", color=INK, fontsize=10.5)
    fig.text(0.01, 0.01, "stripes.cpp singleton, then census_figure.py (analyse.py's figure, labels fixed)",
             color=INK2, fontsize=7)
    fig.tight_layout(rect=(0, 0.03, 1, 1))
    fig.savefig(os.path.join(figdir, "census.svg"), metadata={"Date": None})
    plt.close(fig)


if __name__ == "__main__":
    main()

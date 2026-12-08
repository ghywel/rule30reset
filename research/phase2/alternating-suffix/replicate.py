#!/usr/bin/env python3
"""The centre column's run census on a range of ticks, from a packed centre column (K139).

Usage: python3 replicate.py CENTRE.bin LO HI PREFIX

CENTRE.bin holds the single cell's centre column, bit t = tick t, low bit first, 1 = black
(claudeIntel's K92.5.D file for t < 2^25). Only ticks below HI are read.

A run is a maximal run of the whole column from tick 0. It is counted when it starts at a
tick >= LO and the tick after its end is below HI: the counting rule of stripes.cpp, so
LO = 0, HI = 2^24 must reproduce S-census.tsv exactly.

Writes PREFIX-census.tsv (as stripes.cpp writes it) and PREFIX-long.tsv (every counted run of
length >= 20). For each colour it prints analyse.py's chi-square against 2^-k (the same bins
and p), a Monte Carlo p under the exact multinomial law (200,000 draws, seed 20261208), the
standardised residual of every bin, and the longest run in the range.
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyse import chi2_geometric  # noqa: E402


def main():
    if len(sys.argv) != 5:
        print(__doc__)
        sys.exit(1)
    path, lo, hi, prefix = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    b = np.unpackbits(np.fromfile(path, dtype=np.uint8), bitorder="little")
    assert 0 <= lo < hi <= len(b), "range outside the file"
    b = b[:hi]
    change = np.flatnonzero(b[1:] != b[:-1]) + 1
    starts = np.concatenate(([0], change))
    after = np.concatenate((change, [hi]))  # the tick after each run; unknown for the last run
    keep = (starts >= lo) & (after < hi)
    starts, lengths = starts[keep], (after - starts)[keep]
    colours = b[starts]

    census = {}
    for c in (1, 0):
        ls = lengths[colours == c]
        u, n = np.unique(ls, return_counts=True)
        census[c] = {int(k): int(v) for k, v in zip(u, n)}
    top = max(max(census[1]), max(census[0]))
    with open(prefix + "-census.tsv", "w") as f:
        f.write("length\tblack_runs\twhite_runs\n")
        for k in range(1, top + 1):
            if census[1].get(k, 0) or census[0].get(k, 0):
                f.write(f"{k}\t{census[1].get(k, 0)}\t{census[0].get(k, 0)}\n")
    with open(prefix + "-long.tsv", "w") as f:
        f.write("colour\tstart\tlength\n")
        for s, L, c in zip(starts, lengths, colours):
            if L >= 20:
                f.write(f"{'black' if c else 'white'}\t{s}\t{L}\n")

    print(f"## Centre runs starting in [{lo:,}, {hi:,}) and ending before tick {hi:,}\n")
    print("| colour | runs | mean length | bins | chi-square | p (chi-square) | p (Monte Carlo) | longest (first tick) |")
    print("|---|---|---|---|---|---|---|---|")
    resid = {}
    rng = np.random.default_rng(20261208)
    for c, name in ((1, "black"), (0, "white")):
        cnt = census[c]
        R, K, chi, df, p = chi2_geometric(cnt)
        probs = np.array([2.0 ** -k for k in range(1, K + 1)] + [2.0 ** -K])
        obs = np.array([cnt.get(k, 0) for k in range(1, K + 1)] + [sum(v for k, v in cnt.items() if k > K)], float)
        exp = R * probs
        sims = rng.multinomial(R, probs, size=200000)
        pmc = float((((sims - exp) ** 2 / exp).sum(axis=1) >= chi).mean())
        resid[name] = (obs - exp) / np.sqrt(exp * (1 - probs))
        ls = lengths[colours == c]
        i = int(np.argmax(ls))
        first = int(starts[colours == c][i])
        mean = sum(k * v for k, v in cnt.items()) / R
        print(f"| {name} | {R:,} | {mean:.4f} | {K + 1} | {chi:.2f} | {p:.4f} | {pmc:.4f} | {int(ls[i])} ({first:,}) |")
    print("\nStandardised residual of each bin, (observed - expected)/sd; the last bin is the tail:\n")
    print("| length | " + " | ".join(resid) + " |")
    print("|---|" + "---|" * len(resid))
    n = max(len(r) for r in resid.values())
    for j in range(n):
        lab = str(j + 1) if j < n - 1 else f">= {n}"
        print(f"| {lab} | " + " | ".join(f"{r[j]:+.2f}" if j < len(r) else "" for r in resid.values()) + " |")
    print()


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""The exact table of the folder's README, as Markdown rows, from a levels file of claudeCloud_pair_rate.

Usage: claudeCloud_pair_md.py LEVELS.tsv [FIRST_LEVEL]
"""
import math
import sys

rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
first = int(sys.argv[2]) if len(sys.argv) > 2 else 1
Q = {0: 1}
for r in rows:
    Q[int(r[0])] = int(r[12])
S = {0: 1.0}
print("| Ticks L | Words N(L+1) | Extra bits η(L+1) | η·√(L+1) | Best forecast right | Not forced | Agreement S(L) | Collision bits |")
print("|---:|---:|---:|---:|---:|---:|---:|---:|")
for r in rows:
    L = int(r[0]); n = L + 1; eta = float(r[4]); full = 4 ** L
    S[L] = sum(4 ** (L - j) * Q[j] for j in range(L + 1)) / 8 ** L
    if L >= first:
        print("| %d | %s | %.9f | %.5f | %.4f%% | %.4f | %.6f | %.5f |" % (
            L, format(4 * int(r[2]), ","), eta, eta * math.sqrt(n), 100 * (1 - int(r[5]) / full),
            int(r[6]) / full, S[L], math.log2(S[L - 1] / S[L])))

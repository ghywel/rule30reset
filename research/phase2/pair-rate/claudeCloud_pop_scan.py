#!/usr/bin/env python3
"""How the cloning run's loss rate depends on the number of pairs it carries (K135, a control after the fact).

Usage: claudeCloud_pop_scan.py A B PREFIX:PAIRS [PREFIX:PAIRS ...]

For each run of claudeCloud_agree_mc (its PREFIX-deaths.tsv and its number of pairs) this prints, over ticks
[A, B): the mean over runs of -log2(surviving share) per tick, the standard error across runs, half the
variance of one run's logarithm per tick (the amount by which a mean of logarithms reads high), and the rate
with that taken off. It then fits rate = floor + k / PAIRS through the raw rates by weighted least squares.
"""
import math
import sys


def load(prefix, P, a, b):
    d = [list(map(int, l.split("\t")[1:])) for l in list(open(prefix + "-deaths.tsv"))[1:]]
    R = len(d[0])
    per = [sum(-math.log2(1 - d[t][r] / P) for t in range(a, b)) for r in range(R)]
    m = sum(per) / R
    var = sum((x - m) ** 2 for x in per) / (R - 1)
    return m / (b - a), math.sqrt(var / R) / (b - a), var * math.log(2) / 2 / (b - a), R


def main():
    a, b = int(sys.argv[1]), int(sys.argv[2])
    pts = []
    print("ticks [%d, %d)" % (a, b))
    print("   pairs  runs  raw rate (s.e.)      half-variance  corrected")
    for arg in sys.argv[3:]:
        prefix, P = arg.rsplit(":", 1)
        P = int(P)
        rate, se, hv, R = load(prefix, P, a, b)
        print("%8d  %4d  %.5f (%.5f)   %.5f        %.5f" % (P, R, rate, se, hv, rate - hv))
        pts.append((1.0 / P, rate, se))
    if len(pts) >= 2:
        w = [1 / s ** 2 for _, _, s in pts]
        sw = sum(w); sx = sum(wi * x for wi, (x, _, _) in zip(w, pts)); sy = sum(wi * y for wi, (_, y, _) in zip(w, pts))
        sxx = sum(wi * x * x for wi, (x, _, _) in zip(w, pts)); sxy = sum(wi * x * y for wi, (x, y, _) in zip(w, pts))
        det = sw * sxx - sx * sx
        k = (sw * sxy - sx * sy) / det
        f = (sxx * sy - sx * sxy) / det
        print("fit: rate = %.5f (+- %.5f) + %.1f / pairs" % (f, math.sqrt(sxx / det), k))
        for x, y, s in pts:
            print("   pairs %7d: measured %.5f, fit %.5f, miss %+.1f s.e." % (round(1 / x), y, f + k * x, (y - f - k * x) / s))


if __name__ == "__main__":
    main()

# Development: fit candidate laws to the exact increments at lengths <= 21 and
# print what each says at lengths 22..27. Linear coefficients by least squares,
# the shift s (and power p) by grid search.
import sys, math
import numpy as np
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
eta = {int(r[0]) + 1: float(r[4]) for r in rows}            # eta_n, n = level+1
Q = {0: 1}
for r in rows: Q[int(r[0])] = int(r[12])
S = {0: 1.0}
for L in range(1, max(Q) + 1): S[L] = sum(4 ** (L - j) * Q[j] for j in range(L + 1)) / 8 ** L
eta2 = {L: math.log2(S[L - 1] / S[L]) for L in range(1, max(Q) + 1)}
def lin(cols, ys):
    A = np.stack(cols, axis=1); p, *_ = np.linalg.lstsq(A, ys, rcond=None); return p, np.abs(A @ p - ys).max()
def run(name, data, tag, lo):
    ns = np.array([n for n in sorted(data) if n >= lo], float); ys = np.array([data[int(n)] for n in ns])
    out = []
    one = np.ones_like(ns)
    p, w = lin([one, 1 / ns], ys); out.append(("plateau a+b/n", "a=%.5f b=%.4f" % tuple(p), w, lambda n, p=p: p[0] + p[1] / n))
    best = None
    for s in np.arange(-8, 20.001, 0.01):
        p, w = lin([one, 1 / (ns + s)], ys)
        if best is None or w < best[1]: best = (p, w, s)
    p, w, s = best; out.append(("plateau a+b/(n+s)", "a=%.5f b=%.4f s=%.2f" % (p[0], p[1], s), w, lambda n, p=p, s=s: p[0] + p[1] / (n + s)))
    best = None
    for s in np.arange(-8, 20.001, 0.01):
        p, w = lin([1 / np.sqrt(ns + s)], ys)
        if best is None or w < best[1]: best = (p, w, s)
    p, w, s = best; out.append(("root c/sqrt(n+s)", "c=%.5f s=%.2f" % (p[0], s), w, lambda n, p=p, s=s: p[0] / math.sqrt(n + s)))
    best = None
    for s in np.arange(-8, 20.001, 0.05):
        for q in np.arange(0.2, 1.5001, 0.005):
            p, w = lin([1 / (ns + s) ** q], ys)
            if best is None or w < best[1]: best = (p, w, s, q)
    p, w, s, q = best; out.append(("power c/(n+s)^p", "c=%.5f s=%.2f p=%.3f" % (p[0], s, q), w, lambda n, p=p, s=s, q=q: p[0] / (n + s) ** q))
    best = None
    for s in np.arange(-8, 20.001, 0.01):
        p, w = lin([one, 1 / np.sqrt(ns + s)], ys)
        if best is None or w < best[1]: best = (p, w, s)
    p, w, s = best; out.append(("root+plateau a+c/sqrt(n+s)", "a=%.5f c=%.5f s=%.2f" % (p[0], p[1], s), w, lambda n, p=p, s=s: p[0] + p[1] / math.sqrt(n + s)))
    print("== %s, fitted on %s >= %d" % (name, tag, lo))
    for mname, ps, w, f in out:
        print("  %-27s %-32s worst miss %.1e | value*sqrt at 22 24 27: %s | value at 27: %.6f | at 1e6: %.5f" % (
            mname, ps, w, " ".join("%.5f" % (f(n) * math.sqrt(n)) for n in (22, 24, 27)), f(27), f(1e6)))
for lo in (12, 15, 17):
    run("Shannon eta_n", eta, "n", lo)
for lo in (12, 15, 17):
    run("collision eta2_L", eta2, "L", lo)
print("exact S(L):", " ".join("%d:%.6f" % (L, S[L]) for L in (1, 2, 4, 8, 12, 16, 20)))
print("exact eta2:", " ".join("%d:%.5f" % (L, eta2[L]) for L in range(1, 21)))

import sys, math
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
print(" L  n   eta_n        eta*sqrt(n)  eta*sqrt(L)  err(L)      err*sqrt(L)  unforced   U*sqrt(L)  err/U    eta/U    coll-rate")
prevc = None
cs = {}
# full-level collision: sum_j 4^(L-j) Q_j, with Q_0 = 1
Q = {0: 1}
for r in rows: Q[int(r[0])] = int(r[12])
for r in rows:
    L = int(r[0]); n = L + 1; eta = float(r[4]); full = 4 ** L
    err = int(r[5]) / full; U = int(r[6]) / full
    coll = sum(4 ** (L - j) * Q[j] for j in range(L + 1)) / 16 ** L       # P(two starts give same level-L state | same driver) * ... 
    cs[L] = coll
    rate = (-math.log2(cs[L]) + math.log2(cs[L - 1])) if L - 1 in cs else float("nan")
    print("%2d %2d  %.9f  %.6f     %.6f     %.7f   %.5f      %.6f   %.5f    %.4f   %.4f   %.6f" % (
        L, n, eta, eta * math.sqrt(n), eta * math.sqrt(L), err, err * math.sqrt(L), U, U * math.sqrt(L), err / U, eta / U, rate))

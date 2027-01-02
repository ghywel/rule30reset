# The clock theorem (Rule30RingEdges.clock) by plain simulation, from the rule alone.
# Column 0 is the clock 1^(P-1) 0. The columns to the west are forced: next = (this column one tick later) xor (this or its eastern neighbour).
# The forced columns repeat in space: that is the ring. Then run a row that is the ring far to the west, the forced cells up to 0, random cells next, the ring again beyond.
import random, sys
random.seed(406)
def chain(u):
    P = len(u); c = [u, [u[(t+1) % P] ^ u[t] for t in range(P)]]; first = {}; j = 0      # column 0 hides its neighbour when black; when white it sees white
    while (k := (tuple(c[j]), tuple(c[j+1]))) not in first:
        first[k] = j; c.append([c[j+1][(t+1) % P] ^ (c[j+1][t] | c[j][t]) for t in range(P)]); j += 1
    return c, first[k], j - first[k]                                                    # columns, place from which they repeat, ring size
step = lambda x: [0] + [x[i-1] ^ (x[i] | x[i+1]) for i in range(1, len(x)-1)] + [0]
ok = True; out = []
for P in range(10, 20):
    c, a, n = chain([1]*(P-1) + [0]); e = lambda p: c[a + (-p-a) % n][0]; out.append("%d:%d (%d)" % (P, n, a))
    for trial in range(3):
        T = 6*P; K = random.randrange(1, 40); L = -max(a+300, 400) - T - 2; R = K + 2*T + 2
        y = [(c[-p][0] if -p < len(c) else e(p)) if p <= 0 else random.randrange(2) if p <= K else e(p) for p in range(L, R+1)]
        x = [e(p) for p in range(L, R+1)]; X = [x]; Y = [y]
        for t in range(T): X.append(step(X[-1])); Y.append(step(Y[-1]))
        at = lambda Z, t, p: Z[t][p-L]
        ok &= all(at(Y, t, 0) == (t % P != P-1) for t in range(T+1))                    # column 0 is the clock
        ok &= all(at(Y, t+P, p) == at(Y, t, p) for p in range(-300, 1) for t in range(T-P+1))   # every column to the west repeats
        ok &= all(at(X, P, p) == at(X, 0, p) for p in range(-300, 1))                   # the ring returns after P ticks
        ok &= all(at(Y, t, p) == at(X, t, p) for t in range(T+1) for p in range(-a-200, -a+1))  # far to the west y is the ring at every tick
        ok &= any(X[T][i] != Y[T][i] for i in range(T+1, len(x)-T-1)) or x == y          # and the change never heals
print("clock P : cells of its ring (column from which on the chain repeats):", ", ".join(out))
print("column 0, the west, the ring and its return:", "all agree" if ok else "MISMATCH")

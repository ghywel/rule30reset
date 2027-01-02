# clock.svg: the same left side beside two different random right halves. picture.py OUT
import random, sys
P, T, A, B, S = 10, 64, 112, 46, 4                                          # clock, ticks shown, columns west and east of the clock, size of a cell
c = [[1]*(P-1) + [0]]; c.append([c[0][(t+1) % P] ^ c[0][t] for t in range(P)])
while len(c) < A+T+3: c.append([c[-1][(t+1) % P] ^ (c[-1][t] | c[-2][t]) for t in range(P)])
def rows(seed):
    random.seed(seed); x = [c[j][0] for j in range(len(c)-1, -1, -1)] + [random.getrandbits(1) for _ in range(B+T+3)]; z = len(c)-1
    for t in range(T):
        yield x[z-A:z+B+1]; x = [0] + [x[i-1] ^ (x[i] | x[i+1]) for i in range(1, len(x)-1)] + [0]
W, H = (A+B+1)*S, T*S; gap = 36; out = []
text = lambda x, y, s, size=13, color="#52514e", weight=400, anchor="start": out.append('<text x="%d" y="%d" font-size="%d" font-weight="%d" fill="%s" text-anchor="%s">%s</text>' % (x, y, size, weight, color, anchor, s))
text(24, 34, "One left side, any right side", 20, "#0b0b0b", 600)
text(24, 56, "The orange column is black for nine ticks and white for one, for ever. Its left side is a row of 155 cells that repeats, the same in both pictures.")
for k, seed in enumerate((1, 2)):
    X, Y = 24 + k*(W+gap), 92; d = []; clock = []
    out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="#ffffff"/><rect x="%d" y="%d" width="%d" height="%d" fill="#e4edf9"/>' % (X, Y, W, H, X, Y, A*S, H))
    for t, r in enumerate(rows(seed)):
        assert r[A] == (t % P != P-1)
        i = 0
        while i <= A+B:
            j = i
            while j <= A+B and r[j] and j != A: j += 1
            if j > i: d.append("M%d %dh%dv%dh-%dz" % (X+i*S, Y+t*S, (j-i)*S, S, (j-i)*S))
            if j == A and r[A]: clock.append("M%d %dh%dv%dh-%dz" % (X+A*S, Y+t*S, S, S, S))
            i = j+1
    out.append('<path d="%s" fill="#2b2b29"/><path d="%s" fill="#eb6834"/>' % ("".join(d), "".join(clock)))
    text(X, Y-10, "ring, repeats every 10 ticks"); text(X+W, Y-10, "random start %d" % (k+1), anchor="end")
text(24, 92+H+24, "Each row is one tick, time runs down. 112 columns to the west of the clock, 46 to the east.", 12)
w, h = 48 + 2*W + gap, 92+H+44
open(sys.argv[1], "w").write('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="system-ui, sans-serif" shape-rendering="crispEdges"><title>A ten-tick clock with the same left side beside two random right halves</title><rect width="%d" height="%d" fill="#fcfcfb"/>%s</svg>\n' % (w, h, w, h, "".join(out)))

# Independent check of locks.txt (found by locks.cpp). locks.py words | locks.py rings [N ...]
# words: beside each word a fixed column repeats the word; then the forced columns to the shield, a closed strip, random cells. Every column to the shield must repeat for 3000 ticks.
# rings: finitely many cells of the ring's row are changed, and the plain rule runs on the line for 1200 ticks. Nothing west of the change may ever differ, the columns
#        up to the shield must repeat, and the last difference must move one cell a tick.
import random, sys
random.seed(406)
T = []                                                                       # (P, N, shield, reading, {word: (distance, shield, reading)})
for l in open("locks.txt"):
    if l[0] != "#":
        f = l.split(); T.append((int(f[0]), int(f[1]), f[4], f[5], {w: (int(d), s, r) for w, _, x in (a.partition("@") for a in f[6:]) for d, s, r in [x.split(":")]}))
def west(a, b): P = len(a); return tuple(a[(t+1) % P] ^ (a[t] | b[t]) for t in range(P))
def read(s, r): return tuple(map(int, s)), tuple(int(c == "1") for c in r)
def strips(s, r):                                                            # greatest set of strips closed under every supply from beyond that shows the reading
    P = len(s)
    for W in (8, 10, 12, 13, 14):
        M = (1 << W) - 1; nx = [[[(((x << 1) | c) ^ (x | x >> 1 | o << (W-1))) & M for x in range(M+1)] for o in (0, 1)] for c in (0, 1)]
        al = [bytearray(s[t] or (x & 1) == r[t] for x in range(M+1)) for t in range(P)]; ch = True
        while ch and all(map(any, al)):
            ch = False
            for t in range(P-1, -1, -1):
                B = al[(t+1) % P]; a, b = nx[s[t]]
                for x in range(M+1):
                    if al[t][x] and not (B[a[x]] and B[b[x]]): al[t][x] = 0; ch = True
        if all(map(any, al)): return W, al
def words():
    n = 0
    for w in sorted({w for t in T for w in t[4]}, key=lambda w: (len(w), w)):
        for P, N, _, _, near in T:
            if w not in near or (len(w) == 8 and N == 7) or len(w) > 8: continue
            d, s, r = near[w]; s, r = read(s, r); cols = [s, west(s, r)]
            while len(cols) <= d: cols.append(west(cols[-1], cols[-2]))
            cols = cols[:d+1][::-1]; W, al = strips(s, r); good = True
            for _ in range(3):
                t0 = random.randrange(P); x = random.choice([v for v in range(1 << W) if al[t0][v]])
                row = [c[t0] for c in cols[1:]] + [x >> i & 1 for i in range(W)]; row += [random.getrandbits(1) for _ in range(3002)]
                v = sum(b << i for i, b in enumerate(row)); one = (1 << len(row)) - 1
                for t in range(t0, t0+3000):
                    good &= all((v >> i & 1) == c[t % P] for i, c in enumerate(cols[1:])); v = (((v << 1) | cols[0][t % P]) ^ (v | v >> 1)) & one
            print("%-9s ring %5d, %2d ticks, width %3d: %s" % (w, N, P, d+W, "holds" if good else "FAILS"), flush=True); n += good
    print("locks that hold:", n)
def rings(want):
    best = {}
    for t in T: best.setdefault(t[1], t)
    for N in want or sorted(n for n in best if n <= 3000):
        P, _, s, r, _ = best[N]; s, r = read(s, r); cols = [s, west(s, r)]; seen = {}
        while (k := (cols[-1], cols[-2])) not in seen: seen[k] = len(cols)-1; cols.append(west(*k))
        i0 = seen[k]; ring = cols[i0:i0+N][::-1]; corr = cols[:i0][::-1]; assert len(ring) == N and len(cols)-1-i0 == N
        W, al = strips(s, r); Z = 1200; t0 = random.randrange(P); x = random.choice([v for v in range(1 << W) if al[t0][v]]); pat = lambda c: ring[c % N][t0]
        L = max(2*N, 300) + Z; R = 2*Z + len(corr) + W + 20; mid = [c[t0] for c in corr] + [x >> i & 1 for i in range(W)]
        und = [pat(c) for c in range(-L, R)]; row = und[:L] + mid + und[L+len(mid):]; v, u = (sum(b << i for i, b in enumerate(a)) for a in (row, und)); one = (1 << L+R) - 1
        d = v ^ u; top = d.bit_length(); n0 = bin(d).count("1"); span = top - (d & -d).bit_length() + 1; low = L+R; ok = d > 0
        for t in range(1, Z+1):
            v = ((v << 1) ^ (v | v >> 1)) & one; u = ((u << 1) ^ (u | u >> 1)) & one; d = (v ^ u) >> t << t; low = min(low, (d & -d).bit_length()-1-L)
            ok &= d.bit_length() == top + t and all((v >> L+i & 1) == c[(t0+t) % P] for i, c in enumerate(corr))
        print("ring %4d, %2d ticks: %3d cells changed within %3d, west of them nothing ever differs, %3d more columns repeat: %s" % (N, P, n0, span, len(corr), "holds" if ok and low >= 0 else "FAILS"), flush=True)
words() if sys.argv[1] == "words" else rings([int(x) for x in sys.argv[2:]])

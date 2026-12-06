"""frontBound of the kit's Rule30FrontLaw, computed on the free single seed (K131, development, not registered).

frontBound 0 = 0, frontBound 1 = 1, and frontBound (j + 2) is u + 1 for the first tick u >= max(frontBound j,
frontBound (j + 1)) at which diagonal j + 1 is black, or that maximum if there is none. Diagonal j at tick t is the
cell at site j - t (D j t = cell t (j - t)), so a read of diagonal j before tick j is a read east of the centre.
"Never black again" is judged within the simulated ticks. Prints each depth's front and every read east of the centre.
Run: python3 claudeCloud_frontbound.py [depth] [ticks]   (defaults 41 and 3000; about a minute)
"""
import sys

DEPTH = int(sys.argv[1]) if len(sys.argv) > 1 else 41
T = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
W = T + 5
row = [0] * (2 * W + 1)
row[W] = 1
cells = [row]
for _ in range(T):
    r = cells[-1]
    n = [0] * (2 * W + 1)
    for i in range(1, 2 * W):
        n[i] = r[i - 1] ^ (r[i] | r[i + 1])
    cells.append(n)


def D(j, t):
    return cells[t][W + j - t]


fb = [0, 1]
east = []
for j in range(0, DEPTH - 1):
    m = max(fb[j], fb[j + 1])
    if m < j + 1:
        east.append((j + 2, j + 1, m, j + 1 - m))
    u = next((u for u in range(m, T) if D(j + 1, u) == 1), None)
    fb.append(u + 1 if u is not None else m)
print("depth frontBound:", [(j, fb[j]) for j in range(len(fb))])
for k, d, m, s in east:
    print(f"frontBound {k} reads diagonal {d} from tick {m}, at site +{s} (east of the centre)")

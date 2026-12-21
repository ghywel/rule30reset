"""Phase-by-phase counterexamples to spatially uniform flip updates."""

import re
import sys
from pathlib import Path


def history(kit):
    mod = Path(kit) / "lean/Ruliology/CellularAutomata/Rule30UniversalLeftSide.lean"
    B = int(re.search(r"def B : Nat := (0x[0-9a-fA-F]+)", mod.read_text()).group(1), 16)
    mask = (1 << 53209) - 1

    def step(x):
        return ((x << 2) ^ ((x << 1) | x)) & mask

    p = 1
    for t in range(72000):
        p = step(p)
    assert p == B
    strip = [p]
    for t in range(17):
        strip.append(step(strip[-1]))
    assert strip[16:] == strip[:2]
    return strip


def mismatch(f, g, r):
    # Physical depths j of parent x, inside depths 0…53207 for all samples.
    # f consumes j+1 in child, next f consumes j+2 in grandchild.
    first = {}
    for j in range(r, 53207 - r):
        k = f[j - r : j + r + 1]
        if k in first:
            if g[first[k]] != g[j]:
                return first[k], j, k, g[first[k]], g[j]
        else:
            first[k] = j
    return None


def main(kit):
    a = history(kit)
    bits = lambda n: format(n, "053209b")[::-1]
    print("All 53209 bits match the kit literal at tick 72000, period 16")
    print("phase radius westDepth1 westDepth2 commonFlipWindow answers")
    for p in range(16):
        f = bits(a[p] ^ (a[p + 1] >> 1))
        g = bits((a[p + 1] >> 1) ^ (a[p + 2] >> 2))
        for r in range(1, 25):
            u = mismatch(f, g, r)
            if u is None:
                break
            last = u
        assert r < 24
        i, j, w, b, c = last
        print(p, r - 1, i, j, w, b + c)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main(sys.argv[1])

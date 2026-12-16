"""R218: exact same-label product of projections of the kit's closed set.
Usage from the project root: python3 research/phase2/representation/one-phase/windows.py
An ambiguous sign is allowed BOTH readings, independently, even if the real trajectory is stricter.
"""
from pathlib import Path
import re

src = Path("Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30Certificates/AlternatingArrivals.lean")
windows = list(map(int, re.findall(r"\d+", src.read_text().split("def closedSet : List Nat := [")[1].split("]")[0])))
assert len(set(windows)) == len(windows) == 777


def step(x, wall):
    return ((x << 1) | wall) ^ (x | (x >> 1))


def low(x):
    return (x & -x).bit_length()-1


def orient(x, w):
    return sum((((x >> j) ^ j) & 1) << (w-1-j) for j in range(w))


def even(x, w):
    for j in range(1, w, 2):
        if (x >> j) & 1:
            return int(j % 4 == 1)
    return None


def gaussian(x, w):
    for j in range(0, w-3, 4):
        d = 2*(((x >> (j+2)) & 1)-((x >> (j+1)) & 1))-((x >> (j+3)) & 1)
        if d:
            return int((d < 0) ^ (j % 8 == 4))
    return None


def graph(w):
    mask = (1 << w)-1
    vals = sorted({x & mask for x in windows})
    idx = {x:i for i,x in enumerate(vals)}
    nxt = [set() for _ in vals]
    rev = [set() for _ in vals]
    for x in windows:
        a = idx[x & mask]
        for u in range(4):
            y = step(step(x | (u << 12), 0), 1) & mask
            b = idx[y]
            nxt[a].add(b)
            rev[b].add(a)
    return vals, nxt, rev


def bits(xs):
    return sum(1 << j for j in xs)


def move(rows, edges):
    out = [0]*len(rows)
    for r, dest in zip(rows, edges):
        for i in dest:
            out[i] |= r
    # symmetric input, so the second axis can also be propagated by ORing rows
    cols = [0]*len(rows)
    for i, dest in enumerate(edges):
        m = bits(dest)
        for j, r in enumerate(out):
            if r >> i & 1:
                cols[j] |= m
    return [a & b for a,b in zip(cols, rows)]


def test(g, labels):
    vals, nxt, rev = g
    k = [bits(j for j,x in enumerate(vals) if x%2 == b) for b in (0,1)]
    labs = [bits(j for j,x in enumerate(labels) if x in (b,None)) for b in (0,1)]
    mask = [(labs[b] if b is not None else labs[0] | labs[1]) for b in labels]
    def layers(edges):
        out = [mask]
        while True:
            v = move(out[-1],edges)
            if v == out[-1]:
                return out
            out.append(v)
    def diff(a,b):
        return sum((r & s & k[1-x%2]).bit_count() for r,s,x in zip(a,b,vals))//2
    left, right = layers(nxt), layers(rev)
    if d := diff(left[-1],right[-1]):
        return "ambiguous="+str(d)
    opts = [(i+j+1,i,j) for i,a in enumerate(left) for j,b in enumerate(right) if not diff(a,b)]
    size,i,j = min(opts)
    return f"{size} [{-i},+{j}]"


if __name__ == "__main__":
    print("lengths at white ticks", sorted({low(x) for x in windows}))
    print("lengths at black ticks", sorted({low(step(x,0)&2047) for x in windows}))
    for w in [7,8,9,10,11,12]:
        g = graph(w)
        print("width", w, "states",len(g[0]), "edges",sum(map(len,g[1])), flush=True)
        for phase in [0,1]:
            xs = [step(x,0)&((1<<(w-1))-1) if phase else x for x in g[0]]
            n = w-phase
            table = {"parity":[low(x)%2 if x else None for x in xs],
                     "i√2":[even(x,n) for x in xs], "−1+i":[gaussian(x,n) for x in xs],
                     "01":[int(x%4==2) for x in xs], "+2":[(x>>1)&1 for x in xs]}
            if w == 7:
                for m in range(1,7):
                    table[f"zero≥{m}"]=[int(x%(1<<m)==0) for x in xs]
                for m in range(1,65):
                    table[f"cut {m}/64"]=[int(orient(x,6)<m) for x in xs]
            for name,row in table.items():
                print("WB"[phase],name,"unknown",row.count(None),test(g,row),flush=True)

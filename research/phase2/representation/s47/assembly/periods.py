"""Independent check of the least code periods in the stripe length K (CodeClock, ShortPeriods).
Row 0: sites -1..-K hold the stripe (black first at -1), then h suffix digits, then tail;
centre and east random. Read the centre at ticks K+1..K+h. No code shared with gptM5."""
import random, sys
random.seed(47)

def run(row, lo, ticks):
    # row: dict-free list over sites lo..lo+len-1; outside is white
    cells = row[:]
    out = []
    for t in range(1, ticks + 1):
        n = len(cells)
        new = [0] * (n + 2)
        ext = [0, 0] + cells + [0, 0]
        for i in range(n + 2):
            # new site lo-1+i : left = ext[i], centre = ext[i+1], right = ext[i+2]
            new[i] = ext[i] ^ (ext[i + 1] | ext[i + 2])
        cells, lo = new, lo - 1
        out.append(cells[0 - lo])  # centre value at this tick
    return out

def code(K, h, east, tail):
    table = {}
    for w in range(2 ** h):
        suf = [(w >> j) & 1 for j in range(h)]
        west = [1 - (j % 2) for j in range(K)] + suf + tail      # depth 0,1,... = sites -1,-2,...
        lo = -len(west)
        row = west[::-1] + east                                  # sites lo..len(east)-1, east[0] is the centre
        c = run(row, lo, K + h)
        table[tuple(suf)] = tuple(c[K:K + h])                    # ticks K+1..K+h
    return table

res = {}
for h in range(1, 8):
    m = h // 4 + 1                                              # least m with h < 4m
    K0 = 7 * m + 2
    eastA = [random.randint(0, 1) for _ in range(K0 + 80)]
    eastB = [random.randint(0, 1) for _ in range(K0 + 80)]
    tail = [random.randint(0, 1) for _ in range(8)]
    tabs = {K: code(K, h, eastA if K % 2 else eastB, tail) for K in range(K0, K0 + 70)}
    assert all(len(set(t.values())) == 2 ** h for t in tabs.values())   # bijective
    # east-independence spot check
    assert code(K0, h, eastB, tail) == tabs[K0]
    least = set()
    for K in range(K0, K0 + 34):
        p = next(p for p in range(1, 36) if tabs[K + p] == tabs[K])
        least.add(p)
    res[h] = sorted(least)
print(res)

#!/usr/bin/env python3
"""Independent check of the S75 statements from the rule alone. Standard library only.

Rows are written west to east. A row is a Python integer, bit i is the cell at column i. A periodic row with a finite
change is run on a long ring, and only ticks at which nothing can have come round the ring are used."""
import random, time
random.seed(75)
t0 = time.time()
bad = 0
def check(name, ok, more=""):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name + (": " + str(more) if more != "" else ""))

def tick(x, n):
    """One tick on a ring of n cells: new = west xor (cell or east)."""
    full = (1 << n) - 1
    west = ((x << 1) | (x >> (n - 1))) & full
    east = (x >> 1) | ((x & 1) << (n - 1))
    return west ^ (x | east)
slow = lambda row: [row[i - 1] ^ (row[i] | row[(i + 1) % len(row)]) for i in range(len(row))]
num = lambda row: sum(c << i for i, c in enumerate(row))
check("the fast tick is the rule", all(tick(num(r), len(r)) == num(slow(r)) for r in ([random.randrange(2) for _ in range(random.randrange(3, 40))] for _ in range(300))))

def spread(word, cells, T):
    """Change the cells (offsets) of the row `word` repeated; return per tick the first and last changed column."""
    L = len(word); k = (2 * T + 200) // L + 1; n = L * k; mid = L * (k // 2)
    e = num([int(c) for c in word] * k); y = e
    for c in cells: y ^= 1 << (mid + c)
    out = []
    for t in range(T + 1):
        d = e ^ y
        out.append(((d & -d).bit_length() - 1 - mid, d.bit_length() - 1 - mid, d))
        e, y = tick(e, n), tick(y, n)
    return out, mid

# 1. Spatial periods 7 and 11: one flipped cell.
for word, c in (("0111000", -5), ("00101011101", -2)):
    out, _ = spread(word, [0], 6000)
    first = [a for a, b, d in out]
    check(f"{word}, cell 0 flipped, 6,000 ticks: every column up to {c} is untouched", min(first) > c, f"the first changed column stays in {min(first)}..{max(first)}")
    check(f"{word}: the last changed cell moves one cell a tick", all(b == t for t, (a, b, d) in enumerate(out)))
    check(f"{word}: the word has its own length as least period", all(word != word[j:] + word[:j] for j in range(1, len(word))))
double = lambda word: word + word
out, _ = spread(double("0111000"), [0], 1000)
check("the same row read with spatial period 14", min(a for a, b, d in out) > -5)

# 2. Which rows of rings of 6, 8 and 10 cells run into the checkerboard, and the late rows.
def necklace(L): return [w for w in range(1 << L) if w == min(((w >> j) | (w << (L - j))) & ((1 << L) - 1) for j in range(L))]
alt = lambda w, L: all((w >> i & 1) != (w >> ((i + 1) % L) & 1) for i in range(L))
late, wait, board = {}, {}, {}
for L in (6, 8, 10):
    nxt = [tick(w, L) for w in range(1 << L)]
    image = set(range(1 << L)); layers = 0
    while True:
        new = {nxt[w] for w in image}
        if new == image: break
        image = new; layers += 1
    late[L], wait[L] = sorted(w for w in image if not alt(w, L)), layers
    b = {w for w in range(1 << L) if alt(w, L)}
    while True:
        more = {w for w in range(1 << L) if nxt[w] in b} | b
        if more == b: break
        b = more
    board[L] = b
check("late rows off the checkerboard on 6, 8 and 10 cells", [len(late[L]) for L in (6, 8, 10)] == [1, 49, 36], [len(late[L]) for L in (6, 8, 10)])
check("every ring row is on a cycle after so many ticks", [wait[L] for L in (6, 8, 10)] == [10, 16, 46], [wait[L] for L in (6, 8, 10)])

# 3. Finite changes of every such row, up to rotation.
T = 2500; runs = [0, 0]; worst = None; stuck = []
for L in (6, 8, 10):
    for w in necklace(L):
        word = "".join(str(w >> i & 1) for i in range(L))
        for cells in ([0], sorted(random.sample(range(24), random.randrange(2, 12)))):
            out, mid = spread(word, cells, T if w not in board[L] else 700)
            if w in board[L]:
                runs[1] += 1
                near = [d >> (mid - 30) & ((1 << 61) - 1) for a, b, d in out[-60:]]
                if len(set(near)) > 1: stuck.append(word)          # the difference to a constant checkerboard is constant
            else:
                runs[0] += 1
                a, b, _ = out[-1]
                if worst is None or a > worst[0]: worst = (a, word, cells)
                if any(out[t][1] - out[t][0] <= t + 20 for t in range(T - 200, T + 1)): stuck.append(word)
check(f"{runs[0]} finite changes off the checkerboard: after {T} ticks the changed stretch is wider than t + 20", not stuck, f"slowest: column {worst[0]} on {worst[1]}")
check(f"{runs[1]} finite changes of rows that run into the checkerboard: 61 columns are constant after 640 ticks", not stuck)

# 4. The lemma behind the proof, with its own search: if the columns up to c have been right for a while, column c+1 is right.
def cell(a, b, c): return a ^ (b | c)
def decided(L, rows, W, back):
    """Undisturbed rows (words read from column c on) at ticks t-3, t-2, ... ; the columns up to c are right from tick t-back on.
    Windows of the W cells after column c: keep those with which c stays right. Is cell c+1 then right at tick t?"""
    live = {tuple(x >> i & 1 for i in range(W)) for x in range(1 << W)}
    for s in range(3 - back, len(rows) - 1):
        now, nxt = rows[s], rows[s + 1]
        if s == 3: live = {v for v in live if v[0] != (now >> 1 & 1)}   # a wrong cell c+1 at tick t
        if not live: return True
        new = set()
        for v in live:
            if cell(now >> (L - 1) & 1, now & 1, v[0]) != (nxt & 1): continue
            r = (now & 1,) + v
            for extra in (0, 1):
                q = r + (extra,)
                new.add(tuple(cell(q[i], q[i + 1], q[i + 2]) for i in range(W)))
        live = new
    return not live
need = {}
for L in (6, 8, 10):
    for m in late[L]:
        rows = [m]
        for _ in range(26): rows.append(tick(rows[-1], L))
        need[L, rows[3]] = min((b for b in range(4) if decided(L, rows, 3 if b else 3, b) or decided(L, rows, 8, b)), default=99)
check("column c+1 is right once the columns up to c have been right for at most 3 ticks", max(need.values()) <= 3, {k: sum(v == k for v in need.values()) for k in sorted(set(need.values()))})
def five(L, m):
    """Ticks until five more columns are right, one after the other."""
    total = 0
    for _ in range(5):
        w = 0
        while True:                                                   # the least wait after which the need is met for good
            x, ok = m, True
            for s in range(4):
                if s >= w and need[L, x] > s: ok = False
                x = tick(x, L)
            if ok: break
            w += 1
        for _ in range(w): m = tick(m, L)
        total += w
        m = (m >> 1) | ((m & 1) << (L - 1))
    return total
check("five columns take at most four ticks", max(five(L, m) for L in (6, 8, 10) for m in late[L]) == 4)
print(("all checks passed" if not bad else f"{bad} FAILED") + f", {time.time() - t0:.0f} seconds")

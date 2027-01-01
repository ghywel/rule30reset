#!/usr/bin/env python3
"""Independent check of the S75 statements from the rule alone. Standard library only, 10 seconds.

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
T = 2500; runs = [0, 0]; worst = None; stuck = []; over = []; apart = []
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
                # west_of_difference for every pair of ticks: 3*x + t over the wrong cells behind the line, against 3*i + N
                first, low = cells[0], None
                for N, (a, b, _) in enumerate(out):
                    if 4 * (a - first) + 468 < 5 * N: low = min(3 * a + N, 3 * a + N if low is None else low)
                    if low is not None: over.append(3 * a + N - low)
                start = max(0, 4 * (cells[-1] - first) + 469)       # the constant of `spreads` in the Lean proof
                apart += [3 * (b - a) + 4 * start + 315 - 4 * N for N, (a, b, _) in enumerate(out)]
check(f"{runs[0]} finite changes off the checkerboard: once behind the line the wrong cells go west at 1/3 or faster, up to 315", max(over) <= 315, f"largest excess seen {max(over)}; slowest run: column {worst[0]} after {T} ticks on {worst[1]}")
check("  and the outermost wrong cells of every row are 4t/3 columns apart, up to the constant", min(apart) >= 0)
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

# 5. The speed: cells k+1, k+2, k+3 right for six ticks, then k+3 wrong, and the columns up to k right meanwhile.
# All contents of the light cone, no windows. How many ticks later is column k wrong?
def delays(L, m):
    rows = [m]
    for _ in range(15): rows.append(tick(rows[-1], L))
    hit = []
    for free in range(1 << 12):
        x = 0
        for i in range(4): x |= (m >> (i % L) & 1) << i
        x |= free << 4                                                # the cells k .. k+15
        when = None
        for s in range(16):
            want = rows[s]
            if (x ^ want) & 1: when = s; break
            if s < 6 and (x ^ want) >> 1 & 7: break
            if s == 6 and not (x ^ want) >> 3 & 1: break
            x = ((x << 1 | want >> (L - 1) & 1) ^ (x | x >> 1)) & ((1 << (15 - s)) - 1)
        else: when = 99
        if when is not None: hit.append(when - 6)
    return hit
hits = [d for L in (6, 8, 10) for m in late[L] for d in delays(L, m)]
check("a first wrong cell after six right ticks: three columns farther west a cell is wrong at most nine ticks later", max(hits) == 9 and min(hits) >= 3, f"{len(hits)} cases, {min(hits)} to {max(hits)} ticks")
out, _ = spread("11100", [0], 6000)
first = [a for a, b, d in out]
check("11100, cell 0 flipped, 6,000 ticks: all wrong cells are at column -5 - t/3 or east of it", all(3 * a + 15 >= -t for t, a in enumerate(first)), f"first wrong column {first[-1]}")
check("  it repeats: five columns in every 15 ticks", all(first[t + 15] == first[t] - 5 for t in range(5985)))

# 6. Spatial periods 1 to 6: from tick 7 on, no tail with a wrong first cell keeps all columns to the west right. The cells of
# the tail are tried one by one. D[n+1][s] is the cell of tick s, n-1-s columns east of the first one; the one of tick n must be right.
def longest(L, m, depth):
    """Column c is bit 0 of the ring m. For how many ticks can it stay right if the cell after it is wrong?"""
    rows = [m]
    for _ in range(depth + 2): rows.append(tick(rows[-1], L))
    right = lambda s, j: rows[s] >> ((1 + j) % L) & 1                  # column c+1+j
    D = [[right(s, -2 - s) for s in range(depth + 2)], [right(s, -1 - s) for s in range(depth + 2)]]
    choice = [[1 - right(0, 0)]]; best = 0; tried = 0
    while choice:
        if not choice[-1]:
            choice.pop()
            if len(D) > 2: D.pop()
            continue
        n = len(choice); d = [choice[-1].pop()]; tried += 1
        p, q = D[n - 1], D[n]
        for s in range(n): d.append(p[s] ^ (q[s] | d[s]))
        if d[n] != right(n, -1): continue
        best = max(best, n)
        if n >= depth: return n, tried
        D.append(d + [right(n + 1, -2)]); choice.append([0, 1])
    return best, tried
small = []; cases = 0
for L in (4, 5, 6):
    seven = set()
    for w in range(1 << L):
        for _ in range(7): w = tick(w, L)
        if not (L % 2 == 0 and alt(w, L)): seven.add(w)
    for m in seven:
        n, tried = longest(L, m, 40); small.append(n); cases += tried
check("rings of 4, 5 and 6 cells after 7 ticks: a wrong cell next to column c makes column c wrong", max(small) < 40, f"{len(small)} rows, after at most {max(small) + 1} ticks, {cases} tails tried")

# 7. At spatial period 10 a row can go on healing. Going back by one tick, the next row and two cells at the eastern end fix a row.
# A cut moves six columns a tick, and the N cells after it are read as a word. We look for words that no choice in the east can spoil.
word = "1011100000"; L = len(word); N = 26; CUT = 3
orbit = [num([int(c) for c in word])]
for _ in range(3): orbit.append(tick(orbit[-1], L))
shift = next(s for s in range(L) if all((orbit[3] >> ((i + s) % L) & 1) == (orbit[0] >> i & 1) for i in range(L)))
def true(t, i): return orbit[t % 3] >> ((i - t // 3 * shift) % L) & 1
assert (18 - shift) % L == 0                                          # so after three ticks the cut sees the same cells again
def before(t, w, a, b):
    """The cells after the cut one tick earlier, or None if a cell up to the cut is wrong there."""
    c = 6 * t + CUT; y = {c + len(w): a, c + len(w) + 1: b}
    for i in range(c + len(w), c - 24, -1):
        y[i - 1] = (w[i - c - 1] if i > c else true(t, i)) ^ (y[i] | y[i + 1])
        if i - 1 <= c - 6 and y[i - 1] != true(t - 1, i - 1): return None
    return tuple(y[i] for i in range(c - 5, c + len(w) + 2))
pairs = ((0, 0), (0, 1), (1, 0), (1, 1)); keep = [set(), set(), set()]
for last in range(3):
    now = {()}
    for t in range(36 + last, 0, -1):
        now = {y[:N] for w in now for p in pairs for y in [before(t, w, *p)] if y}
        if t <= 12: keep[(t - 1) % 3] |= now
changed = True
while changed:
    changed = False
    for m in range(3):
        for w in list(keep[m]):
            if any(y is None or y[:N] not in keep[(m - 1) % 3] for p in pairs for y in [before(m + 3, w, *p)]): keep[m].discard(w); changed = True
where = [{next(k for k in range(N) if w[k] != true(m, 6 * m + CUT + 1 + k)) for w in keep[m]} for m in range(3)]
check("1011100000: words of 26 cells that every step back keeps, whatever stands farther east", min(map(len, keep)) > 0 and where == [{0}, {1}, {1}], f"{[len(k) for k in keep]}, the first wrong cell 1, 2, 2 cells after a cut that moves 6 columns a tick")
# one such row, made backwards for 300 ticks with random choices and then run forwards
T = 300; w = random.choice(sorted(keep[T % 3])) + tuple(random.randrange(2) for _ in range(60))
for t in range(T, 0, -1): w = before(t, w, random.randrange(2), random.randrange(2))
lo, hi = -40, CUT + len(w); y = [true(0, i) if i <= CUT else w[i - CUT - 1] for i in range(lo, hi + 1)]; front = []
for t in range(T):
    front.append(next(lo + k for k, c in enumerate(y) if c != true(t, lo + k)))
    y = [y[k - 1] ^ (y[k] | y[k + 1]) for k in range(1, len(y) - 1)]; lo += 1
    y = [true(t + 1, i) for i in range(lo - 2, lo)] + y; lo -= 2       # right cells in the west
steps = [b - a for a, b in zip(front, front[1:])]
check("  a row made backwards with random choices, run forwards for 300 ticks: its first wrong cell moves 7, 6, 5 columns in turn", steps == ([7, 6, 5] * T)[:T - 1])
check("  no wrong cell of this row is behind the line", max(5 * t - 4 * (x - front[0]) for t, x in enumerate(front)) <= 468)
print(("all checks passed" if not bad else f"{bad} FAILED") + f", {time.time() - t0:.0f} seconds")

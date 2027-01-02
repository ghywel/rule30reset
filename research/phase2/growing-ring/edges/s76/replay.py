#!/usr/bin/env python3
"""Independent check of the S76 statements from the rule alone. Standard library only, 3 seconds.

A row is a Python integer, bit i is the cell i places east of the west end. A word is a column that repeats it, read down.
The left side of a word is built column by column. Every claim is then tested by running the rule forwards on whole rows."""
import random, time
random.seed(76)
t0 = time.time(); bad = 0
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
coins = lambda n: [random.randrange(2) for _ in range(n)]
check("the fast tick is the rule", all(tick(num(r), len(r)) == num(slow(r)) for r in (coins(random.randrange(3, 40)) for _ in range(300))))

def sees(c, right, ticks):
    """What the column c(0), c(1), … sees of the right half `right`, for so many ticks: 1 at its own black ticks."""
    r = list(right); out = []
    for t in range(ticks):
        out.append(c(t) | r[0])
        r = [(c(t) if i == 0 else r[i - 1]) ^ (r[i] | r[i + 1]) for i in range(len(r) - 1)]
    return out
def west(a, s, T, P, most=10 ** 6):
    """Columns 0, -1, -2, … from column 0 and what it sees. A column is given by its ticks 0, …, T+P-1 and has period P from
    tick T on. Stops when a pair (column, what it sees) comes back. Returns the columns, where the ring begins, its size."""
    a, s = tuple(a), tuple(s); at = {}; cols = []
    while (a, s) not in at:
        at[a, s] = len(cols); cols.append(a)
        if len(cols) > most: return cols, None, None
        b = tuple(x ^ y for x, y in zip(a[1:] + (a[T],), s)); a, s = b, tuple(x | y for x, y in zip(b, a))
    return cols, at[a, s], len(cols) - at[a, s]
word = lambda w: (lambda t: int(w[t % len(w)]))
def settle(w, right, T):
    """What w sees from tick 0 on beside `right`, with T warm-up ticks, or None if it has no period len(w) from tick T on."""
    P = len(w); s = sees(word(w), right, T + 3 * P)
    return s[:T + P] if s[T:T + 2 * P] == s[T + P:] else None

def at_edge(w, near, T, ticks):
    """Build the ring e and the row y of the theorem: y has the column w and the cells `near` at 1, 2, …, and is e beyond
    them. Run both and return what the theorem claims, tested cell by cell."""
    P = len(w); s = settle(w, near + coins(T + 3 * P + 2), T); assert s is not None
    near = near + coins(max(0, T + 4 * P - len(near)))           # cells that fix what the word sees for the first ticks
    s = settle(w, near + coins(T + 3 * P + 2), T); assert s is not None
    cols, pre, n = west([word(w)(t) for t in range(T + P)], s, T, P)
    k = (ticks + len(near) + pre + 40) // n + 3; N = n * k; zero = n * 2 + pre + 5   # column 0 is bit `zero` of a ring of N cells
    ring = lambda i: cols[pre + (-i - pre) % n][0]
    e = [ring(i - zero) for i in range(N)]
    cut = zero + len(near) + 1; y = list(e)
    for i in range(zero - pre, zero + 1): y[i] = cols[zero - i][0]
    for i, v in enumerate(near): y[zero + 1 + i] = v
    y[cut] = 1 - e[cut]
    changed = [i - zero for i in range(N) if e[i] != y[i]]
    E, Y = [num(e)], [num(y)]
    for t in range(ticks): E.append(tick(E[-1], N)); Y.append(tick(Y[-1], N))
    first = min(((d & -d).bit_length() - 1) for d in (a ^ b for a, b in zip(E, Y))) - zero
    low = (1 << (zero + 1)) - 1; far = ((1 << (zero + 1)) - 1) >> (2 * n) << (2 * n)
    return dict(pre=pre, ring=n, changed=(len(changed), min(changed), max(changed)), first=first,
                space=all(tick_space(x, N, n) for x in E[:3]),
                time=E[T + P] == E[T], beat=all((Y[t + P] ^ Y[t]) & low == 0 for t in range(T, ticks - P)),
                column=all(Y[t] >> zero & 1 == word(w)(t) for t in range(ticks + 1)),
                near=all(Y[0] >> (zero + 1 + i) & 1 == v for i, v in enumerate(near)),
                last=all((a ^ b).bit_length() - 1 == cut + t for t, (a, b) in enumerate(zip(E, Y)) if cut + t < N - 1),
                moves=E[T + 1] != E[T])
def tick_space(x, N, n): return ((x >> n) | ((x & ((1 << n) - 1)) << (N - n))) == x

# 1. The thirty words that the kit excludes one by one: eight rings.
table = """01111111 0000000011 0011111111 0111111111 00000000001 00000000011 00111111111 01011111111 01111111111 000000000001
000000000011 000111111111 001111111111 010111111111 011111111111 0000000000001 0000000000011 0000000000101 0000000001011
0000000010011 0000000101111 0000111111111 0001011111111 0001111111111 0010111111111 0011111111101 0011111111111
0101111111111 0110111111111 0111111111111""".split()
sizes, fine, tried = {}, True, 0
for w in table:
    T = 8 * len(w); got = set()
    for _ in range(12):
        s = settle(w, coins(T + 3 * len(w) + 2), T)
        if s is None: fine = False; continue
        got.add(west([word(w)(t) for t in range(T + len(w))], s, T, len(w))[2]); tried += 1
    sizes[w] = sorted(got)
count = {}
for w in table: count[tuple(sizes[w])] = count.get(tuple(sizes[w]), 0) + 1
check("thirty words, 12 random right halves each: what the word sees repeats after 8 periods", fine and tried == 360)
check("one ring size for each word, eight in all", count == {(7,): 1, (60,): 1, (138,): 5, (143,): 1, (155,): 3, (275,): 4, (533,): 4, (689,): 11}, {k[0]: v for k, v in sorted(count.items())})

# 2. excluded_at_edge: ring, finite change, prescribed cells, and nothing to the west ever differs.
runs = []
for w in table + ["1" * k + "0" for k in range(9, 16)] + ["1111111110" + "11111111100", "11111111110000", "1" * 9 + "0" * 9]:
    for m in (0, random.randrange(1, 30)):
        runs.append((w, at_edge(w, coins(m), 8 * len(w) if "1" * 9 not in w + w else 0 if w[0] == "1" else 2 * len(w), 500)))
need = ("space", "time", "beat", "column", "near", "last", "moves")
check("words at the edge of their rings, 500 ticks", all(all(r[k] for k in need) for _, r in runs), f"{len(runs)} rows, rings of {min(r['ring'] for _, r in runs)} to {max(r['ring'] for _, r in runs)} cells")
check("no cell west of the first changed one ever differs", all(r["first"] == r["changed"][1] or r["first"] >= -r["pre"] for _, r in runs), f"first difference at columns {min(r['first'] for _, r in runs)} to {max(r['first'] for _, r in runs)}")
check("every row was changed in finitely many cells, at least one", all(r["changed"][0] > 0 for _, r in runs), f"{min(r['changed'][0] for _, r in runs)} to {max(r['changed'][0] for _, r in runs)} cells")

# 3. excluded_needs_ring: with any right half the whole history repeats in space, from the first tick on.
good = True
for w in table[:12] + ["1" * 11 + "0"]:
    P, T = len(w), 8 * len(w); ticks = 120
    right = coins(T + 3 * P + 300); s = settle(w, right, T); cols, pre, n = west([word(w)(t) for t in range(T + P)], s, T, P)
    L = pre + 2 * n + ticks + 20; N = L + len(right); row = num([cols[j if j < pre else pre + (j - pre) % n][0] for j in range(L - 1, -1, -1)] + right)
    for t in range(ticks + 1):                                   # bits t … L-1-pre are the columns west of the ring's beginning that are still right
        good &= (row >> (L - 1)) & 1 == word(w)(t)
        good &= (((row >> n) ^ row) >> t) & ((1 << (L - pre - n - t)) - 1) == 0
        row = tick(row, N)
check("beside 13 words and random right halves the history repeats in space at each of 121 ticks", good)

# 4. ring_to_the_west: every column with period P and every sight, for small T and P; the bounds.
worst = {}
for T, P in ((0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 2), (2, 3)):
    H = T + P; big = 0; end = 0
    for a in range(2 ** H):
        for h in range(2 ** H):
            A = [a >> t & 1 for t in range(H)]; cols, pre, n = west(A, [(h | a) >> t & 1 for t in range(H)], T, P); big = max(big, n); end = max(end, pre)
    worst[T, P] = (big, end)
check("all columns and sights with T + P up to 5: the ring has at most 4^(T+P) cells and begins as soon", all(n <= 4 ** (T + P) and e <= 4 ** (T + P) for (T, P), (n, e) in worst.items()), worst)

# 5. one_left_side: long black runs, no period needed.
same = only = True
for _ in range(40):
    u = []
    while len(u) < 420: u += [1] * random.randrange(9, 30) + [0] * random.randrange(1, 12)
    sides = set()
    for _ in range(4):
        a, s = u[:400], sees(lambda t: u[t], coins(402), 400); left = []
        for j in range(120):
            left.append(a[0]); b = [x ^ y for x, y in zip(a[1:], s)]; a, s = b, [x | y for x, y in zip(b, a)]
        sides.add(tuple(left))
    same &= len(sides) == 1
    left = list(sides.pop()); right = coins(130)
    def column(cells):
        row = num(cells[::-1] + right); out = []
        for t in range(120): out.append(row >> 119 & 1); row = tick(row, 250)
        return out
    only &= column(left) == u[:120]
    for j in random.sample(range(120), 12):
        other = list(left); other[j] ^= 1; c = column(other); only &= c[:j] == u[:j] and c[j] != u[j]
check("40 columns with black runs of 9 to 29 ticks and no period: the same left side beside 4 random right halves", same)
check("no other left side: one changed cell at column -j changes column 0 at tick j, and not before", only)

# 6. The numbers of the essay.
got = []
for P in range(10, 17):
    w = "1" * (P - 1) + "0"; cols, pre, n = west([int(c) for c in w], settle(w, coins(3 * P + 2), 0), 0, P); got.append((P - 1, n, pre))
check("nine to fifteen black ticks and one white tick", [g[1] for g in got] == [155, 275, 138, 689, 728, 540, 325], got)
check("1,000 right halves beside eleven black ticks and one white tick: one sight", len({tuple(sees(word("1" * 11 + "0"), coins(14), 12)) for _ in range(1000)}) == 1)
def least(w, T):
    s = settle(w, coins(T + 3 * len(w) + 2), T); cols, pre, n = west([word(w)(t) for t in range(T + len(w))], s, T, len(w)); return cols, pre, n
cols, pre, n = least("01111111", 64); e = [cols[pre + (-i - pre) % n][0] for i in range(n)]
orbit, r = set(), [1, 0, 0, 0, 0, 0, 0]
for _ in range(8): orbit |= {tuple(r[j:] + r[:j]) for j in range(7)}; r = slow(r)
check("the ring beside 01111111 is a later row of 1000000, up to a shift", tuple(e) in orbit, "".join(map(str, e)) + f", it begins {pre} columns from the word")
for B in (1, 2):
    lcm = 1
    for q in range(1, 2 ** B + 1):
        g, h = lcm, q
        while h: g, h = h, g % h
        lcm = lcm * q // g
    L = 10 * lcm; w = "1" * L + "0"; cols, pre, n = west([int(c) for c in w], settle(w, coins(3 * len(w) + 2), 0), 0, len(w), 20000)
    check(f"rings_unbounded for B = {B}, the word of {L} black ticks and one white tick", n is None or n > B, "no return within 20,000 columns" if n is None else f"{n} cells")
print(f"\n{bad} failed")
print(f"{time.time() - t0:.0f} s", file=__import__('sys').stderr)
raise SystemExit(bad != 0)

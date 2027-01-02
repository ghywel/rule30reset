"""S77, independent replay from the bare rule. It uses no transfer maps and nothing from the Lean source.
For every ring of N cells it tabulates the successor, and so the predecessors. Then it checks
1. the first tick: lost(1, N), the number of ordered pairs of different rings with one successor, and the relation of the counts;
2. both halves of every_tick, and total_loss, for every t and T up to 12;
3. the word 0^(2T-2) 11100000: a ring that contains it has exactly one predecessor after each of the next T ticks;
4. the slot: in every ring without a predecessor the first 2T + 9 cells can be overwritten so that they hold the word, one cell
   after their beginning, and the ring still has no predecessor; so at least the share 2^-L of these rings has the word there;
5. the proof's count: different rings without a predecessor that contain the word cost different states in each of the ticks 1 to T + 1;
and as controls: Rule 90 breaks 2, a word with two white cells fewer breaks 3, and no slot with fewer free cells does 4.
Usage: python3 -I replay.py"""
import time
t0, checks, failures = time.time(), 0, 0


def check(name, ok, note=''):
    global checks, failures
    checks += 1; failures += not ok
    print('ok  ' if ok else 'FAIL', name, note, '(%.1f s)' % (time.time() - t0), flush=True)


def table(N, rule=30):
    m = (1 << N) - 1; out = []
    for x in range(1 << N):          # bit N-1-i is cell i, so the written word reads from west to east
        west, east = (x >> 1) | ((x & 1) << (N - 1)), ((x << 1) & m) | (x >> (N - 1))
        out.append(west ^ (x | east) if rule == 30 else west ^ east)
    return out


# the rule on three cells, by hand: 100, 011, 010 and 001 give a black cell
assert [table(3)[int(w, 2)] >> 1 & 1 for w in ('111', '110', '101', '100', '011', '010', '001', '000')] == [0, 0, 0, 1, 1, 1, 1, 0]
TOP = 18
succ = {N: table(N) for N in range(1, TOP + 1)}
pred = {}
for N, s in succ.items():
    c = [0] * (1 << N)
    for y in s: c[y] += 1
    pred[N] = c
p = [3, 1, 1]
for n in range(3, TOP + 1): p.append(p[-1] + 2 * p[-3])


def losses(s, N, ticks=14):
    alive, out = set(range(1 << N)), [0]
    for _ in range(ticks): alive = {s[x] for x in alive}; out.append((1 << N) - len(alive))
    return out


lost = {N: losses(succ[N], N) for N in succ}
by_number = {N: [pred[N].count(k) for k in range(5)] for N in succ}
check('first tick: 2 lost(1, N) + 2 [3 | N] = p(N) + 1', all(2 * lost[N][1] + 2 * (N % 3 == 0) == p[N] + 1 for N in succ), f'N = 1..{TOP}: {[lost[N][1] for N in succ]}')
check('ordered pairs of different rings with one successor: 1 + p(N)', all(sum(c * (c - 1) for c in pred[N]) == p[N] + 1 for N in succ))
check('as many rings without a predecessor as with two, plus two if 3 | N; at most three', all(b[0] == b[2] + 2 * (N % 3 == 0) and b[3] == (N % 3 == 0) and b[4] == 0 and sum(b) == 1 << N for N, b in by_number.items()))


def every_tick(l, N, T, t):
    L = 2 * T + 9; q = N // L
    return l[t + 1] <= l[t] + l[1] and (1 << L) ** q * (l[t] + l[1] - l[t + 1]) <= ((1 << L) - 1) ** q * l[1]


def total_loss(l, N, t):
    L = 2 * t + 7; q = N // L
    return l[t] <= t * l[1] and (1 << L) ** q * (t * l[1] - l[t]) <= ((1 << L) - 1) ** q * t * l[1]


check('every_tick for all t <= T <= 12', all(every_tick(lost[N], N, T, t) for N in succ for T in range(13) for t in range(T + 1)))
check('total_loss for all t <= 12', all(total_loss(lost[N], N, t) for N in succ for t in range(13)))
ninety = {N: losses(table(N, 90), N) for N in (13, 15, 17)}
check('control: Rule 90 on 13, 15 and 17 cells loses half at once and then nothing', all(l[1] == 1 << (N - 1) and l[1] == l[9] for N, l in ninety.items()))
check('control: so every_tick is false for it at T = 1', not any(every_tick(l, N, 1, 1) for N, l in ninety.items()))

word = lambda T, white=None: '0' * (2 * T - 2 if white is None else white) + '11100000'


def after(N, x, t):
    for _ in range(t): x = succ[N][x]
    return x


def one_each(T, white=None):
    """every ring of up to TOP cells that begins with the word (a rotation brings it there): one predecessor after 1, ..., T ticks"""
    w = word(T, white); n = bad = 0
    for N in range(len(w), TOP + 1):
        free = N - len(w); head = int(w, 2) << free
        for r in range(1 << free):
            n += 1; bad += any(pred[N][after(N, head | r, t)] != 1 for t in range(1, T + 1))
    return n, bad


for T in (1, 2, 3, 4):
    n, bad = one_each(T); check(f'the word for T = {T}: one predecessor after each of the next {T} ticks', bad == 0 and n > 0, f'{n} rings')
check('control: with two white cells fewer it fails for T = 2, 3 and 4', all(one_each(T, 2 * T - 4)[1] > 0 for T in (2, 3, 4)), 'rings, failures: ' + str([one_each(T, 2 * T - 4) for T in (2, 3, 4)]))


def slot(N, T, before=1, behind=2):
    """rings without a predecessor; can the first cells be overwritten by free cells, the word, free cells? And how many have it there"""
    w = word(T); L = before + len(w) + behind; rest = N - L; good = set(); none = 0; marked = 0
    for a in range(1 << before):
        for b in range(1 << behind):
            h = ((a << len(w) | int(w, 2)) << behind | b) << rest
            for r in range(1 << rest):
                if pred[N][h | r] == 0: good.add(r); marked += 1
    bad = 0
    for x, c in enumerate(pred[N]):
        if c == 0: none += 1; bad += (x & ((1 << rest) - 1)) not in good
    return none, bad, marked, L


for T in (1, 2, 3, 4):
    rows = [(N,) + slot(N, T) for N in range(2 * T + 9, TOP + 1)]
    check(f'the slot for T = {T}: always possible, and at least the share 2^-{2 * T + 9} has the word there', bool(rows) and all(b == 0 and m << L >= n for _, n, b, m, L in rows), f'N = {rows[0][0]}..{rows[-1][0]}, {sum(r[1] for r in rows)} rings')
short = {(i, j): sum(slot(N, T, i, j)[1] for T in (1, 2) for N in range(2 * T + 6 + i + j, TOP + 1)) for i, j in ((0, 2), (1, 1), (2, 0), (0, 0))}
check('control: with fewer free cells it is not always possible', all(short.values()), str(short))


def costs(N, T):
    """rings without a predecessor that contain the word somewhere: after t <= T ticks they are different, and each is lost in tick t + 1"""
    w = word(T); start = [x for x, c in enumerate(pred[N]) if c == 0 and w in format(x, f'0{N}b')]
    alive = set(range(1 << N)); ok = True
    for t in range(T + 1):
        then = {succ[N][x] for x in alive}; here = [after(N, x, t) for x in start]
        ok &= len(set(here)) == len(start) and all(y in alive and y not in then for y in here); alive = then
    return ok, len(start)


for T in (1, 2, 3, 4):
    r = [costs(N, T) for N in range(2 * T + 6, TOP + 1)]; check(f'each such ring costs one state in each of the ticks 1 to {T + 1}', all(a for a, _ in r) and sum(n for _, n in r) > 0, f'{sum(n for _, n in r)} rings')
print(checks, 'checks,', failures, 'failures, %.1f seconds' % (time.time() - t0))
raise SystemExit(failures > 0)

"""How far can an unlocked front move in T ticks?

speed.py            the proof's table on every real window, a count over all rows for T <= 6, and the row of Speed.lean
speed.py T1 T2 ...  the exact largest place D(T) of the front, by a SAT solver

A row is the checkerboard left of 0 (black at odd cells), the pair 0, 1 is not white, black, and the ten cells from 0 are
neither 1000111100 nor 1000111010. D(T) is the largest even d for which some such row has cells 0..d-1 clean after T
ticks. Nothing is assumed about the cells to the right. The solver is the one that comes with Lean 4.35.
"""
import glob, os, subprocess, sys

LOCK = ('1000111100', '1000111010')
ROW = 0x100007ee4215f8a69bc98c661277f0b71


def table():
    """Every value of the cells 0..14 beside the black cell -1: the credit pays for each move."""
    def credit(c):
        w = ''.join(map(str, c[:10]))
        return 4 if w == '1000111011' else 2 if w[:5] == '10001' or w == '0000010001' else 0
    windows = tight = 0
    for v in range(1 << 15):
        c = [(v >> i) & 1 for i in range(15)]
        if c[:2] == [0, 1] or ''.join(map(str, c[:10])) in LOCK:
            continue
        p = [1] + c
        d = [p[i] ^ (p[i + 1] | p[i + 2]) for i in range(14)]
        j = 0
        while d[j:j + 2] == [0, 1]:
            j += 2
        assert j in (0, 2, 4) and (j == 4) == (c[:5] == [1, 0, 0, 0, 1])
        assert ''.join(map(str, d[j:j + 10])) not in LOCK
        assert credit(d[j:]) + j <= credit(c) + 2
        windows += 1
        tight += credit(d[j:]) + j == credit(c) + 2
    print('windows', windows, 'all paid,', tight, 'exactly')


def count(T):
    """All rows at once: one big integer per cell, one bit per row."""
    n = 3 * T + 6
    rows = 1 << n
    full = (1 << rows) - 1
    cells = []
    for k in range(n):
        x, w = ((1 << (1 << k)) - 1) << (1 << k), 2 << k
        while w < rows:
            x |= x << w
            w *= 2
        cells.append(x)
    good = cells[0] | (full ^ cells[1])
    for w in LOCK:
        same = full
        for k, b in enumerate(w):
            if k < n:
                same &= cells[k] if b == '1' else full ^ cells[k]
        good &= full ^ same
    for _ in range(T):
        cells = [(cells[i - 1] if i else full) ^ (cells[i] | cells[i + 1]) for i in range(len(cells) - 1)]
    d = 0
    while d < len(cells):
        good &= cells[d] if d % 2 else full ^ cells[d]
        if not good:
            break
        d += 1
    return d - d % 2


def fronts(word, T):
    out = []
    for _ in range(T + 1):
        k = 0
        while (word >> k) & 3 == 2:
            k += 2
        out.append(k)
        word = (word << 1 | 1) ^ (word | word >> 1)
    return out


def solver():
    return glob.glob(os.path.expanduser('~/.elan/toolchains/*v4.35.0/bin/cadical'))[0]


def query(T, d, limit=300):
    """A start row with d clean cells after T ticks, False if there is none, None if the time ran out."""
    number, clauses = {}, []

    def var(t, i):
        return number.setdefault((t, i), len(number) + 1)
    for t in range(T):
        for i in range(d + T - t - 1):
            y, b, r = var(t + 1, i), var(t, i), var(t, i + 1)
            if i == 0:
                clauses += [[y, b, r], [-y, -b], [-y, -r]]
            else:
                a = var(t, i - 1)
                clauses += [[-b, -y, -a], [-b, y, a], [-r, -y, -a], [-r, y, a], [b, r, -y, a], [b, r, y, -a]]
    clauses += [[var(T, i) if i % 2 else -var(T, i)] for i in range(d)]
    clauses.append([var(0, 0), -var(0, 1)])
    for w in LOCK:
        clauses.append([-var(0, i) if b == '1' else var(0, i) for i, b in enumerate(w)])
    text = 'p cnf %d %d\n' % (len(number), len(clauses)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)
    out = subprocess.run([solver(), '-q', '-t', str(limit)], input=text, capture_output=True, text=True).stdout
    if 's UNSAT' in out:
        return False
    if 's SAT' not in out:
        return None
    true = {int(z) for line in out.split('\n') if line.startswith('v') for z in line.split()[1:]}
    row = ''.join('1' if number[(0, i)] in true else '0' for i in range(d + T))
    assert row[:10] not in LOCK and row[:2] != '01'
    assert fronts(int(row[::-1], 2), T)[T] >= d - 1
    return row


def exact(T):
    """The theorem gives D(T) <= 2 T + 4. The solver does not use it: it starts at 2 T + 6."""
    d, word = 2 * T + 6, None
    while True:
        r = query(T, d)
        if r is None:
            return 'undecided at %d' % d
        if r:
            return 'D = %d = 2T%+d  %s' % (d, d - 2 * T, r)
        d -= 2


if __name__ == '__main__':
    if sys.argv[1:]:
        for T in map(int, sys.argv[1:]):
            print('T', T, exact(T), flush=True)
    else:
        table()
        for T in range(1, 7):
            print('all rows, T', T, 'D =', count(T))
        f = fronts(ROW, 60)
        print('row of Speed.lean: front minus 2t at t = 2, 6, ..., 58:', [f[t] - 2 * t for t in range(2, 60, 4)])

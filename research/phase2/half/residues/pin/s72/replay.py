"""claudeM5 (S72): a second route to Rule30EventRecord. Read the moves out of the Lean text, play whole rows from the single
black cell, and test every condition from Rule 30 itself. usage: python3 -I replay.py LEAN_FILE [BLOCKS]"""
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
nums = lambda t: [int(x, 0) for x in re.findall(r'0x[0-9a-f]+|\d+', t)]
part = lambda a, b: s[s.index(a) + len(a):s.index(b, s.index(a))]
entry = nums(part('def entry : List Nat := [', ']'))
loops = [nums(x) for x in re.findall(r'\[([\d, \n]+)\]', part('def serve (d ph : Nat) : Nat :=', 'theorem serve_first'))[:3]]
v = [nums(x) for x in re.findall(r'\[([\d, \n]+)\]', part('def visit (k j : Nat) : Nat :=', 'def tile'))]
white = nums(part('def stay (j : Nat) : Nat := if j % 2 = 0 then', '\n').replace('else', ' '))
black = nums(re.search(r'if j % 2 = 1 then (\d+ else \d+)', s).group(1))
pins = nums(part('def pins : List Nat := [', ']'))


def cases(text):  # the pattern matches of pinNext and pinOff, in order
    return [(a, b, int(c)) for a, b, c in re.findall(r'(\d+|_), (true|false|_) => (\d+)', text)]


def look(table, p, a):
    return next(c for x, y, c in table if x in ('_', str(p)) and y in ('_', 'true' if a else 'false'))


nxt, off = cases(part('def pinNext', '/-- By how')), cases(part('def pinOff', '/-- The seven'))
assert len(entry) == 27 and [len(x) for x in loops] == [9] * 3 and [len(x) for x in v] == [9, 8] and len(pins) == 7
LO, W = -198, 330


def step(r): return (r << 2) ^ ((r << 1) | r)          # bit i + t of the row at tick t is cell i


def block(c, k):
    if not c: return [white[j % 2] for j in range(16 + 2 * k)]
    return v[0] + [black[1 - j % 2] for j in range(9, 9 + 2 * k)] + v[1][:-1]


def record(x, y, t):                                    # number and position sum of the four events, cells -t-1 .. t+1
    x <<= 1; full = (1 << (2 * t + 3)) - 1; out = []
    for p in (~x & full, x):
        for q in (~y & full, y):
            z = p & q; b = bin(z)[:1:-1]
            out.append((z.bit_count(), sum(i for i, c in enumerate(b) if c == '1') - (t + 1) * z.bit_count()))
    return out


def word(k, j): return j == 2 or 6 <= j <= 9 + 2 * k or j == 11 + 2 * k or 14 + 2 * k <= j


def play(b):
    K = len(b); T = 508 + sum(16 + 2 * k for k in range(K)) - 1
    A = [x for k in range(K) for x in block(b[k], k)]; B = [x for k in range(K) for x in block(not b[k], k)]
    row, rec, cen, wrong, mem = 1, [], [1], [], [0, 0, 1, 1, 0, 0, 0, 1, 2]
    for t in range(T):
        true = step(row); new = true
        if t >= 481:
            sh = t + 1 + LO; full = ((1 << W) - 1) << sh
            if t < 508: w = entry[t - 481]
            else:
                u = t - 508; p = (row >> (t + LO)) & 31; a = row >> (t + LO - 1) & 1; w = look(nxt, p, a)
                assert p in pins
                old = mem[u % 9]; mem[u % 9] = look(off, p, a)
                for k in range(13):
                    if k in (7, 8): y = A[u + 1]
                    elif k in (6, 9): y = B[u + 1]
                    else: j = k if k < 6 else k - 4; y = loops[mem[j]][(u + 1 + 9 - j) % 9]
                    w |= y << (5 + 25 * k)
            new = (true & ~full) | (w << sh)
            old = row << 1                             # the parent, in the new row's coordinates
            assert (new ^ true) & ~(old & full) == 0   # wrong only at old black cells of the interval
            live = new & old; assert live & (live << 1) == 0
            r, c = record(row, new, t), record(row, true, t)
            assert all(r[1][i] + r[3][i] == c[1][i] + c[3][i] for i in (0, 1))
            wrong.append((new ^ true).bit_count())
        rec.append(record(row, new, t)); row = new
        cen.append(row >> (t + 1) & 1)
    want = [int(b[k] and word(k, j)) for k in range(K) for j in range(16 + 2 * k)]
    assert cen[508:] == want
    return rec, cen, wrong


if __name__ == '__main__':
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    first = None
    for name, b in [('never', [0] * K), ('always', [1] * K), ('one half', [int(k % 2 + 1 >= 2) for k in range(K)]),
                    ('one third', [int(k % 3 + 1 >= 3) for k in range(K)]), ('two fifths', [int(2 * k % 5 + 2 >= 5) for k in range(K)])]:
        rec, cen, wrong = play(b); first = first or rec
        assert rec == first
        w = cen[508:]
        print(f'{name:10} ticks {len(rec)}, wrong cells {sum(wrong)}, at most {max(wrong)} in a tick, black {sum(w)} of {len(w)}:', ''.join(map(str, w[:80])))
    print('every step legal, every record equal, every centre as stated')

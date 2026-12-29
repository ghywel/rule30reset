"""A second route to OneRecord.lean: read its moves, play whole rows, test every condition from Rule 30 itself."""
import pathlib, re, sys
s = pathlib.Path(__file__).with_name('OneRecord.lean').read_text()
nums = lambda t: [int(x, 0) for x in re.findall(r'0x[0-9a-f]+|\d+', t)]
part = lambda a, b: s[s.index(a) + len(a):s.index(b, s.index(a))]
entry = nums(part('def entry : List Nat := [', ']'))
loops = [nums(x) for x in re.findall(r'\[([\d, \n]+)\]', part('def serve (d ph : Nat) : Nat :=', 'theorem serve_first'))[:3]]
v = [nums(x) for x in re.findall(r'\[([\d, \n]+)\]', part('def visit (k j : Nat) : Nat :=', 'def tile'))]
two = nums(part('def stay (j : Nat) : Nat := if j % 2 = 0 then', '\n').replace('else', ' '))
black = nums(re.search(r'if j % 2 = 1 then (\d+ else \d+)', s).group(1))
pin = {(int(a), b == 'true'): int(c) for a, b, c in re.findall(r'(\d+), (true|false) => (\d+)', part('def pinNext', '/-- By how'))}
pin[25, True] = 22
off = {}
for p, a in pin: off[p, a] = {(22, False): 1, (22, True): 1, (23, False): 2, (24, False): 1, (24, True): 1, (25, False): 1, (25, True): 1}.get((p, a), 0)
assert len(entry) == 27 and [len(x) for x in loops] == [9, 9, 9] and [len(x) for x in v] == [9, 8] and len(pin) == 14
LO, W = -198, 330
def step(r): return (r << 2) ^ ((r << 1) | r)          # bit i + t of the row at tick t is cell i
def block(c, k): return [two[j % 2] for j in range(16 + 2 * k)] if not c else v[0] + [black[1 - j % 2] for j in range(9, 9 + 2 * k)] + v[1][:-1]
def sums(x, y, t):                                     # count and position sum of the four events, cells -t-1 .. t+1
    x <<= 1; full = (1 << (2 * t + 3)) - 1; out = []
    for p in (~x & full, x):
        for q in (~y & full, y):
            z = p & q; b = bin(z)[:1:-1]; out.append((z.bit_count(), sum(i for i, c in enumerate(b) if c == '1') - (t + 1) * z.bit_count()))
    return out
def play(b, T):
    A = [x for k in range(len(b)) for x in block(b[k], k)]; B = [x for k in range(len(b)) for x in block(not b[k], k)]
    row, rec, cen, wrong, mem = 1, [], [], 0, [0, 0, 1, 1, 0, 0, 0, 1, 2]
    for t in range(T):
        true = step(row); new = true
        if t >= 481:
            sh = t + 1 + LO; full = ((1 << W) - 1) << sh
            if t < 508: w = entry[t - 481]
            else:
                u = t - 508; p = (row >> (t + LO)) & 31; a = bool(row >> (t + LO - 1) & 1); w = pin[p, a]
                old = mem[u % 9]; mem[u % 9] = off[p, a]
                for k in range(13):
                    if k in (7, 8): y = A[u + 1]
                    elif k in (6, 9): y = B[u + 1]
                    else: j = k if k < 6 else k - 4; y = loops[mem[j]][(u + 1 + 9 - j) % 9]
                    w |= y << (5 + 25 * k)
            new = (true & ~full) | (w << sh)
            old = row << 1                             # the parent, in the new row's coordinates
            assert (new ^ true) & ~(old & full) == 0   # wrong only at black cells of the interval
            live = new & old; assert live & (live << 1) == 0
            a, c = sums(row, new, t), sums(row, true, t)
            assert a[1][0] + a[3][0] == c[1][0] + c[3][0] and a[1][1] + a[3][1] == c[1][1] + c[3][1]
            wrong += (new ^ true).bit_count()
        rec.append(sums(row, new, t)); row = new
        cen.append(row >> (t + 1) & 1)
    return rec, cen, wrong
K = 14; T = 508 + sum(16 + 2 * k for k in range(K)) - 1
first = None
for name, b in [('never', [0] * K), ('always', [1] * K), ('one half', [k % 2 for k in range(K)]), ('one third', [int(k * 1 % 3 + 1 >= 3) for k in range(K)])]:
    rec, cen, wrong = play(b, T); first = first or rec
    assert rec == first
    w = cen[507:]; print(f'{name:9} ticks {T}, wrong cells {wrong}, black {sum(w)} of {len(w)}:', ''.join(map(str, w[:90])))
print('all steps legal, all four records equal')

"""Independent S65 diagnostics. Run with python3 finite.py path/to/S65-packet-a.zip.

Uses only the packed data from the two sealed Lean forms. Rule 30 is evaluated
from its eight-bit truth table, with strings written west-to-east.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import re
import sys
from zipfile import ZipFile

with ZipFile(Path(sys.argv[1])) as z:
    def read(suffix):
        return z.read(next(f for f in z.namelist() if f.endswith(suffix))).decode()
    lean = read('/packet/Rule30Submission.lean')
    patch = '\n'.join(s[1:] for s in read('/kit/s65-kit.patch').splitlines() if s.startswith('+'))


def bits(n):
    for i in range(1 << n):
        yield format(i, f'0{n}b')


def interior(row):
    return ''.join(str((30 >> int(row[i:i+3], 2)) & 1) for i in range(len(row)-2))


def step(row):
    return interior(row[-1] + row + row[0])


def row_orbit(row, T, shift_ticks, shift, run, density):
    out = [row]
    for _ in range(T):
        out.append(step(out[-1]))
    assert out[-1] == row and len(set(out[:-1])) == T
    assert out[shift_ticks] == row[shift:] + row[:shift]
    assert max(len(s) for r in out for s in (r+r).split("1")) == run
    assert Fraction(sum(r.count('1') for r in out[:-1]), T*len(row)) == density
    assert all((row[d:] + row[:d]) != row for d in range(1, len(row)))
    print(f'width {len(row)}: time period {T}, longest white run {run}, density {density}')
    return out[:-1]


checker = row_orbit('01', 1, 1, 0, 1, Fraction(1, 2))
wave = row_orbit('1100000100101000111110110', 5, 1, 10, 5, Fraction(12, 25))
ether = row_orbit('1000000', 4, 4, 0, 6, Fraction(13, 28))
ring = row_orbit('10001010110010000000000', 138, 6, 2, 10, Fraction(21, 46))
for text in (lean, patch):
    assert f"0b{wave[0][::-1]} : Nat" in text
    arr = text.split('def ring23Rows : Array Nat := #[', 1)[1].split(']', 1)[0]
    assert [int(x, 16) for x in arr.split(',')] == [int(x[::-1], 2) for x in ring[:6]]


def table(name, n):
    def unpack(txt):
        data = txt.split(f'private def {name} :', 1)[1].split('| _ => 0', 1)[0]
        pairs = re.findall(r'\| (\d+) => (0x[0-9a-fA-F]+)', data)
        assert [int(k) for k, _ in pairs] == list(range(n // 32))
        return [int(s, 16) >> (6*j) & 63 for _, s in pairs for j in range(32)]
    entries = unpack(lean)
    assert entries == unpack(patch)
    return entries


def tight(width, L, P, Q, T, U, count):
    H = table(f'rowTable{L}', 2**width)
    E = table(f'edgeTable{L}', 2**(width+1))
    def edge(x, y):
        return E[4*int(x[::-1], 2) + int(y[-1]+y[0], 2)]
    allowed = 0
    A = set()
    for raw in bits(width+2):
        r, s = raw[1:-1], interior(raw)
        if '0'*L in r or '0'*L in s:
            continue
        allowed += 1
        h, g = H[int(s[::-1], 2)], edge(r[1:], s[1:])
        debt = P + H[int(r[::-1], 2)] + edge(r[:-1], s[:-1])
        slack = Q*int(r[0]) + h + g - debt
        assert h <= T and g <= U and slack >= 0
        if slack == 0:
            A.add(raw)
    assert (allowed, max(H), max(E)) == (count, T, U)
    print(f'no {L} whites: {allowed} allowed, {len(A)} tight, potentials ≤ {T} and {U}')
    return A


def rigid(A, expected):
    """On an equality torus every local inequality is tight by telescoping.
    Keep only words with left and right neighbours. Lift by two bits, requiring
    all three old windows and the child window to survive. Every true equality
    word survives these necessary tests. Stop on deterministic spatial cycles.
    """
    for _ in range(10):
        n = len(next(iter(A)))
        while True:
            left, right = {s[:-1] for s in A}, {s[1:] for s in A}
            B = {s for s in A if s[1:] in left and s[:-1] in right}
            if B == A:
                break
            A = B
        print(f'  width {n}: {len(A)} windows after trimming')
        if len(A) == len(left) == len(right):
            break
        A = {r for s in A for tail in ('00','01','10','11') if (r := s + tail)[1:-1] in A
             and r[2:] in A and interior(r) in A}
    assert len(A) == len(left) == len(right)
    succ = {s[:-1]: s[1:] for s in A}
    cycles = set()
    while succ:
        p = start = min(succ)
        row = ''
        while p in succ:
            row += p[0]
            p = succ.pop(p)
        assert p == start
        cycles.add(row)
    def canon(r):
        return min(r[i:]+r[:i] for i in range(len(r)))
    print('  spatial cycles:', sorted(cycles))
    while True:
        images = {canon(step(s)) for s in cycles}
        if images == cycles:
            break
        cycles &= images
    assert cycles == {canon(r) for r in expected}
    print('  recurrent cycles modulo translation:', sorted(cycles))


rigid(tight(6, 6, 12, 25, 30, 31, 249), wave)
rigid(tight(10, 8, 13, 28, 51, 41, 4040), ether)


def periodic(states, f):
    seen = set()
    for x in states:
        path = {}
        while x not in seen:
            seen.add(x)
            path[x] = len(path)
            x = f(x)
        if x in path:
            yield list(path)[path[x]:]


best = {}
for n in range(3, 16):
    for rows in periodic(bits(n), step):
        if '1' not in rows[0]:
            continue
        m = max(len(s) for r in rows for s in (r+r).split('1'))
        density = Fraction(sum(r.count('1') for r in rows), n*len(rows))
        best[m] = min(best.get(m, (1, n)), (density, n))
print('ring minima by exact maximum run, lengths 3–15:',
      [(m, str(d), n) for m, (d, n) in sorted(best.items())])

for p in range(1, 9):
    def west(s):
        a, b = s[:p], s[p:]
        return ''.join(str(int(u) ^ (int(v) | int(z))) for u, v, z in zip(a[1:]+a[0], a, b)) + a
    least = min(Fraction(sum(s[:p].count('1') for s in C), p*len(C))
                for C in periodic(bits(2*p), west) if '1' in C[0])
    print(f'P = {p}: least nonzero periodic-pair bulk density {least}')
    if p <= 4:
        assert least == (Fraction(1, 2) if p <= 3 else Fraction(13, 28))

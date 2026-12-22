"""Every place the new edge can take on its first date, from Rule 30's truth table (M322). Integers and tuples only.

usage: python3 -I places.py [--all] [--wl ESSAY]
  no option     the examples in the essay, the sharp one-tick example and the window d-t..d+2pt on each
  --all         every row of spatial period 1, 3 or 6 that turns white, at every first changed site
  --wl ESSAY    also run the first three Wolfram cells of ESSAY and compare all their values
"""
from itertools import product
import json, pathlib, re, subprocess, sys, tempfile


def cell(a, b, c):
    return (30 >> (4*a + 2*b + c)) & 1


def ring(w):
    n = len(w)
    return tuple(cell(w[i-1], w[i], w[(i+1) % n]) for i in range(n))


def life(w):
    """the rows of the ring up to the first white one, or None"""
    rows, seen = [tuple(w)], {tuple(w)}
    while any(rows[-1]):
        r = ring(rows[-1])
        if r in seen:
            return None
        rows.append(r); seen.add(r)
    return rows


def places(rows, d):
    """distances from the first changed site d of the first black cell at the first white tick of the background"""
    T, p = len(rows) - 1, len(rows[0])
    diag = lambda k: tuple(rows[t][(d+k-t) % p] for t in range(T+1))

    def ext(a, b, bit):
        m = [bit]
        for t in range(T):
            m.append(cell(a[t], b[t], m[t]))
        return tuple(m)
    live, k, found = {(diag(-1), ext(diag(-2), diag(-1), 1 - rows[0][d % p]))}, 0, []
    while live:
        if any(m[T] for _, m in live):
            found.append(k - T)
        live = {(m, ext(b, m, bit)) for b, m in live if not m[T] for bit in (0, 1)}
        k += 1
    assert -T <= found[0] and found[-1] <= 2*p*T, 'outside the window'
    return found


def runs(v):
    out = []
    for q in v:
        if out and q == out[-1][1] + 1:
            out[-1][1] = q
        else:
            out.append([q, q])
    return ', '.join(str(a) if a == b else f'{a}..{b}' for a, b in out)


word = (0, 0, 0, 0, 1, 1)
options = [places(life(word), d) for d in range(6)]
assert [len(v) for v in options] == [1, 1, 2, 1, 1, 32]
print('000011, white at tick', len(life(word)) - 1)
for d, v in enumerate(options):
    print(f'  first change at site {d}: {len(v)} place(s), {runs(v)}')
print('100, white at tick', len(life((1, 0, 0))) - 1)
for d in range(3):
    print(f'  first change at site {d}: {runs(places(life((1, 0, 0)), d))}')
# One tick, period 2: the checkerboard with black odd sites, sites 0..4 changed from 01010 to 10001.
x = lambda i: i % 2
y = lambda i: (1, 0, 0, 0, 1)[i] if 0 <= i < 5 else x(i)
new = [i for i in range(-9, 15) if cell(x(i-1), x(i), x(i+1)) != cell(y(i-1), y(i), y(i+1))]
assert new[0] == 4
print('checkerboard, 01010 to 10001 at sites 0..4: the next row first changes at site', new[0], '= 2p')

if '--all' in sys.argv:
    by = {}
    for p in (1, 3, 6):
        for w in product((0, 1), repeat=p):
            if not any(w) or any(p % q == 0 and w == w[q:] + w[:q] for q in range(1, p)):
                continue
            rows = life(w)
            if rows:
                by.setdefault((len(rows) - 1, p), []).append(places(rows, 0))
    print('tick period rows forced lowest highest most-places')
    for (T, p), v in sorted(by.items()):
        print(f'{T:4d} {p:6d} {len(v):4d} {sum(len(q) == 1 for q in v):6d} {min(q[0] for q in v):6d} '
              f'{max(q[-1] for q in v):7d} {max(map(len, v)):11d}')

if '--wl' in sys.argv:
    draft = pathlib.Path(sys.argv[sys.argv.index('--wl') + 1]).read_text()
    cells = re.findall(r'^```wl\n(.*?)^```', draft, re.M | re.S)
    with tempfile.TemporaryDirectory() as tmp:
        script, output = pathlib.Path(tmp)/'cells.wl', pathlib.Path(tmp)/'values.json'
        script.write_text(';\n'.join(c.rstrip() for c in cells[:3]) + ';\nExport["' + str(output) +
                          '", {panels, dates, options}, "RawJSON"];\n')
        subprocess.run(['wolframscript', '-file', str(script)], check=True)
        got = json.loads(output.read_text())

    def panel(edit):
        row = [word[j % 6] for j in range(-26, 27)]
        row[26] = edit
        out = []
        for t in range(14):
            out.append(row[13-t:40-t])
            row = [cell(*q) for q in zip(row, row[1:], row[2:])]
        return out
    dates = [(len(r) - 1) if (r := life(w)) else 'never' for w in product((0, 1), repeat=6)]
    assert got == [[panel(0), panel(1)], dates, options]
    print('Wolfram cells agree: 756 plotted bits, 64 ring dates and', sum(map(len, options)), 'places on 6 lines.')

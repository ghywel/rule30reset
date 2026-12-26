"""Two whole-line Rule 30 controls. No label inputs needed."""
from fractions import Fraction
from pathlib import Path
import re


def evolve(s):
    return ''.join(str(int(s[j-1]) ^ (int(c) | int(s[(j+1) % len(s)])))
                   for j, c in enumerate(s))


def ray():
    rows = ['1000', '1101', '0001', '1011', '0010', '0111', '0100', '1110']
    assert list(map(evolve, rows)) == rows[1:] + rows[:1]
    assert all(col.count('1') == 4 for col in zip(*rows))
    assert all(s[(-t//2) % 4] == '1' for t, s in enumerate(rows))
    print('period 4 by 8, four black per vertical, all black on floor(-t/2)')


def pinned():
    # Centre is forced. In the finite buffer allow even inconsistent outer neighbours.
    b = 21
    mask = (1 << (b+1)) - 2
    centre, east = '1001', '0111'
    pending = [(0, 1)]
    seen = set()
    while pending:
        p, x = pending.pop()
        if (p, x) in seen:
            continue
        assert x & 1 == int(centre[p]) and (x >> 1) & 1 == int(east[p])
        seen.add((p, x))
        phase = (p+1) % 4
        for h in (0, 1):
            y = x | (h << (b+1))
            z = (((y << 1) ^ (y | (y >> 1))) & mask) | int(centre[phase])
            pending.append((phase, z))
    # Now restore the unforced western half. One Rule 30 equation gives each predecessor.
    c, a = centre, east
    cols = []
    for _ in range(7):
        cols.append(c)
        c, a = ''.join(str(int(c[(p+1)%4]) ^ (int(c[p]) | int(a[p])))
                       for p in range(4)), c
    assert (c, a) == (centre, east)
    assert [s[0] for s in cols] == list('1100100')
    assert sum(s.count('1') != 2 for s in cols) == 3
    print('right buffer', b, 'reachable states', len(seen), 'west from centre', *cols)


def variance():
    data = (Path(__file__).resolve().parents[2] / 'population/displacements/nullray19.txt').read_text()
    terms = [Fraction(int(a), 2**int(b)) for a,b in re.findall(r'c=(-?\d+)/2\^(\d+)', data)]
    assert len(terms) == 19 and terms[15] > 0 and terms[16] > 0
    partial = 1+2*sum(terms)
    print('lag 19 partial',partial,float(partial))


if __name__ == '__main__':
    ray()
    pinned()
    variance()

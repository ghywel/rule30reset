"""Replay the sharp western interruption with explicit two-sided Rule 30 rows.

w is the initial east, bit 0 at site +1. A word starts after two white
centre readings, and ends at its last death before another white.
Each digit 1 or 2 counts the black ticks from a birth through survival.
"""
from itertools import product


def centre(shape, leading='00'):
    return leading + ''.join('1'*int(k)+'0' for k in shape) + '0'


def dates(shape, leading='00'):
    t = len(leading) - 1
    for k in shape:
        if k == '2':
            yield t
        t += 1 + int(k)


def possible(shape, w):
    """Check the eastern requirements only at launches of doubles."""
    launches = set(dates(shape))
    for t, c in enumerate(centre(shape)):
        if t in launches and (w & 1):
            return False
        w = ((w << 1) | int(c)) ^ (w | (w >> 1))
    return True


def replay(shape, east, leading='00', side='W'):
    """Reconstruct a two-sided initial row using the western XOR rule.
    Check it by shrinking the row with the integer truth table 30.
    Return the interruptions on all dates from birth to final death.
    """
    c = list(map(int, centre(shape, leading)))
    n = len(c)-1
    columns = {0:c}
    row = [(east >> i) & 1 for i in range(n+1)]
    e = []
    for b in c:
        e.append(row[0])
        row = [a ^ (d | f) for a, d, f in zip([b]+row, row, row[1:])]
    columns[1] = e
    for j in range(-1, -n-1, -1):
        columns[j] = [b ^ (a | d) for a, b, d in
                      zip(columns[j+1], columns[j+1][1:], columns[j+2])]
    row = [columns[i][0] for i in range(-n, 1)] + [(east >> k) & 1 for k in range(n)]
    west = []
    for t, b in enumerate(c):
        assert row[n-t] == b
        if t < n:
            west.append(row[n-t-1])
            assert west[-1] == columns[-1][t]
            assert row[n-t+1] == e[t]
        row = [(30 >> (4*l + 2*u + r)) & 1 for l,u,r in zip(row,row[1:],row[2:])]
    selected = west if side=='W' else e
    return [t for t in range(len(leading)-1, n-1) if selected[t] == selected[t+1] == 0]


def short_words():
    tested, largest = 0, 0
    for n in range(1,10):
        for lives in product('12',repeat=n):
            shape = ''.join(lives)
            if len(centre(shape))-3>18:
                continue
            if shape == '222222':
                continue  # excluded by double_pair in Doubles.lean
            w = next(i for i in range(113) if possible(shape,i))
            assert replay(shape, w) == []
            tested += 1
            largest = max(largest, w)
    assert tested == 262
    print('Other nonempty shapes through 18 events', tested, 'largest witness', largest)


def strip():
    """Generate the intermediate six-cell sets used in Doubles.lean."""
    def move(x,b):
        return (((x<<1)|b) ^ (x | (x>>1))) & 63
    states = set(range(64))
    masks = []
    for b in map(int,centre('222222')[:13]):
        masks.append(sum(1<<x for x in states))
        states = {move(x | (r<<6),b) for x in states for r in (0,1)}
    masks.append(sum(1<<x for x in states))
    print('Six-cell masks', *(f'0x{x:016x}' for x in masks))
    for a in states:
        for r,u,v in product([0,1], repeat=3):
            y = move(a | (r<<6),0)
            z = move(y | (u<<6),1)
            h = move(z | (v<<6),1)
            assert h in states and y & 1 and not z & 1 and (a|h) & 1
    print('Invariant launch set size',len(states))


if __name__ == '__main__':
    strip()
    short_words()
    for leading, w, expected in (('00',16,[13]), ('00',112,[16]), ('10',59,[])):
        actual = replay('222222',w,leading)
        assert actual == expected
        print('Leading colours', leading, 'east', w, 'W empty dates departing', actual)

"""First future 00 in three adjacent columns. Read a launch row, never its future.
The finite input is extended with white.  Index w is the WEST of the three.
"""
from dataclasses import dataclass


def bit(p):
    return int(p % 5 < 3)


def rule(l, c, r):
    return l ^ (c | r)


MOTIF = {tuple(bit(p + i) for i in range(3)): p for p in range(5)}


@dataclass(frozen=True)
class Forecast:
    ticks: int             # relative to initial row, into the interruption
    columns: str           # all of W,C,E with an empty
    setup: int             # number of direct ticks before using clocks
    phase: int = -1        # phase of W after setup, or -1 for direct decision
    west: int = 0          # distance from W to the first mismatch
    east: int = 0          # distance from E to the first mismatch
    east_time: int = 0     # if the centre kept its travelling pattern
    tail: str = ''         # optional lookahead, including mismatching bit


def east_clock(read, p, u):
    """u sites to the right of E. p is W's phase. read(0) is W."""
    q = (p + 2 + u) % 5
    if q != 2:
        delay = (-2, 0, None, -1, -4)[q]
        return max(1, 3 * u + delay), ''
    y = '0'
    for i in range(1, 6):
        y += str(read(2 + u + i))
        if y == '00':
            return max(2, 3 * u - 3), y
        if y in ('011', '0101', '010000'):
            return 3 * u + 7, y
        if y == '01001':
            return 3 * u + 12, y
    assert y == '010001'
    return 3 * u + 17, y


def west_trail(read, p, d):
    """Three cells ending at the mismatch, moving one step east per tick."""
    a, b, c = (read(-d-i) for i in range(3))
    r = p - d
    for _ in range((d-1) % 10):
        a, b, c = (rule(a, bit(r+1), bit(r+2)),
                   rule(b, a, bit(r+1)), rule(c, b, a))
        r += 3
    return c, b  # sites -3 and -2 relative to W, just before arrival


def by_phase(read, p, setup=0):
    d = 1
    while read(-d) == bit(p-d):
        d += 1
    u = 1
    while read(2+u) == bit(p+2+u):
        u += 1
    b, tail = east_clock(read, p, u)

    def answer(n, cols):
        return Forecast(setup+n, cols, setup, p, d, u, b, tail)
    if b <= d:
        return answer(b, 'E')
    q = (p + 2*d) % 5
    if q in (0, 1):
        return answer(d, 'W')
    if q == 3:
        return answer(d+1, 'C')
    h, k = west_trail(read, p, d)
    if q == 2:
        return answer(d+1, 'W'*k + 'C' + 'E'*(b == d+1))
    return answer(d+2, 'W'*(h and not k) + 'C'*(not k) + 'E')


def forecast(row, w):
    """Extend a finite list of 0/1 with zeros on both sides."""
    def read(i):
        return row[w+i] if 0 <= w+i < len(row) else 0
    # Only non-motif starts need a warm-up. An unsuccessful first step
    # onto the cycle forces a break within the first three transitions.
    for t in range(3):
        v = tuple(read(i) for i in range(3))
        if t <= 1 and v in MOTIF:
            return by_phase(read, MOTIF[v], t)
        def step(i, prev=read):
            return rule(prev(i-1), prev(i), prev(i+1))
        z = ''.join(s for i, s in enumerate('WCE') if not v[i] and not step(i))
        if z:
            return Forecast(t+1, z, t+1)
        read = step
    raise AssertionError('three active transitions require a motif after one tick')

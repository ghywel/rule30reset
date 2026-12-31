"""picture.py FILE.svg: three rows that start as the checkerboard left of 0. Time runs down. Blue cells differ from it.

Top: 40 ticks before a single changed cell, locked for 30 of them. Middle: the row of Speed.lean, never locked, as fast as
such a row can be through tick 42. Bottom: a row with fair random cells from 0 on, not locked.
"""
import random, sys

CELL, LEFT, RIGHT, TICKS = 6, -4, 150, 47
INK, SOFT, PALE, PAPER, BLUE, ORANGE = '#191919', '#666666', '#edeff2', '#ffffff', '#257de0', '#f47230'


def cb(i):
    return i & 1


def past(n):
    """The row n ticks before the checkerboard with cell 0 changed, moved so that its front is at 0."""
    cells, right = {0: 1}, 0
    for _ in range(n):
        lo = min(cells)

        def y(i):
            return cells.get(i, cb(i))
        x = {right: cb(right), right + 1: cb(right + 1)}
        for i in range(right - 1, lo - 9, -1):
            x[i] = y(i + 1) ^ (x[i + 1] | x[i + 2])
        right -= 1
        cells = {i: x[i] for i in range(lo - 8, right + 1)}
    f = min(i for i in cells if cells[i] != cb(i))
    f -= f % 2
    return [cells.get(i + f, cb(i)) for i in range(420)]


def rows(x):
    out = []
    for _ in range(TICKS):
        out.append(x)
        x = [(x[i - 1] if i else 1) ^ (x[i] | x[i + 1]) for i in range(len(x) - 1)]
    return out


random.seed(30)
fast = 0x100007ee4215f8a69bc98c661277f0b71
start = [('Locked at the start: four cells a tick, until the lock ends at tick 30', past(40)),
         ('Not locked, as fast as it gets: on the line at ticks 2, 6, 10, …, 42', [(fast >> i) & 1 for i in range(420)]),
         ('Not locked, an ordinary row', [0, 0] + [random.getrandbits(1) for _ in range(418)])]
W, H = (RIGHT - LEFT) * CELL, TICKS * CELL
X0, Y0, STEP = 56, 78, H + 62
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="Helvetica, Arial, sans-serif">'
     % (X0 + W + 24, Y0 + 3 * STEP - 6), '<rect width="100%%" height="100%%" fill="%s"/>' % PAPER]


def text(x, y, s, size=15, color=INK, anchor='start', weight='normal'):
    o.append('<text x="%s" y="%s" font-size="%d" fill="%s" text-anchor="%s" font-weight="%s">%s</text>'
             % (x, y, size, color, anchor, weight, s))


o.append('<rect x="%d" y="16" width="14" height="14" fill="%s"/>' % (X0, BLUE))
text(X0 + 20, 28, 'differs from the checkerboard', 14)
o.append('<rect x="%d" y="16" width="14" height="14" fill="%s" stroke="#d5d8dd"/>' % (X0 + 238, PALE))
text(X0 + 258, 28, 'agrees with it', 14)
o.append('<line x1="%d" y1="23" x2="%d" y2="23" stroke="%s" stroke-width="2.5"/>' % (X0 + 372, X0 + 400, ORANGE))
text(X0 + 408, 28, '2t + 4, the most a front can move in t ticks unless it starts locked', 14)
for k, (name, x) in enumerate(start):
    top = Y0 + k * STEP
    text(X0, top - 10, name, 16, weight='bold')
    o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s"/>' % (X0, top, W, H, PALE))
    path = []
    for t, r in enumerate(rows(x)):
        i = 0
        while i < RIGHT:
            j = i
            while j < RIGHT and r[j] != cb(j):
                j += 1
            if j > i:
                path.append('M%d %dh%dv%dh-%dz' % (X0 + (i - LEFT) * CELL, top + t * CELL, (j - i) * CELL, CELL, (j - i) * CELL))
            i = j + 1
    o.append('<path d="%s" fill="%s"/>' % (''.join(path), BLUE))
    line = ['%d,%d' % (X0 + (2 * t + 4 - LEFT) * CELL, top + t * CELL + CELL // 2) for t in range(TICKS)]
    o.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="2.5"/>' % (' '.join(line), ORANGE))
    for t in range(0, TICKS, 10):
        text(X0 - 8, top + t * CELL + 9, 'tick 0' if t == 0 else t, 12, SOFT, 'end')
    for i in range(0, RIGHT, 20):
        text(X0 + (i - LEFT) * CELL + 3, top + H + 15, i, 12, SOFT, 'middle')
o.append('</svg>')
open(sys.argv[1], 'w').write('\n'.join(o) + '\n')

#!/usr/bin/env python3
"""claudeCloud_warp_picture.py: two pictures of Rule 30 in relative time (ledger K123).

  python3 claudeCloud_warp_picture.py            writes warp.svg and seed-warp.svg beside this file

warp.svg       One flipped cell on a fair random row (seed 20261204 + offset chosen below). Left: ordinary rows.
               Right: the same cells with every column slid up by the tick at which it first heard the flip, so
               that the news reaches a whole row at once. Underneath: how far each column was slid.
seed-warp.svg  The single black cell. Left: ordinary rows, the settled western wheels tinted. Right: every column
               slid up by its own clock: east by its distance (the right edge), west by the tick at which the
               settled wheels end there.
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from claudeCloud_relative_time import step, seed_onsets          # noqa: E402

INK, PAPER, GRID = '#27313b', '#fbfaf7', '#c8c4bc'
GREY, RED, PINK, TEAL, MUTED = '#b4bac2', '#b3261e', '#ef8f86', '#2a9d8f', '#55606b'
FONT = 'Helvetica, Arial, sans-serif'


def text(x, y, s, size=13, fill=INK, anchor='start', weight='normal'):
    s = s.replace('&', '&amp;').replace('<', '&lt;')
    return '<text x="%.1f" y="%.1f" font-family="%s" font-size="%d" fill="%s" text-anchor="%s" font-weight="%s">%s</text>' % (
        x, y, FONT, size, fill, anchor, weight, s)


PATHS = {}


def runs(x0, y, cell, colours):
    """One row of cells, gathered as run-length boxes into one path per colour (see flush)."""
    i = 0
    n = len(colours)
    while i < n:
        c = colours[i]
        j = i
        while j < n and colours[j] == c:
            j += 1
        if c is not None:
            PATHS.setdefault(c, []).append('M%g %gh%gv%gh%gz' % (x0 + i * cell, y, (j - i) * cell, cell, -(j - i) * cell))
        i = j
    return []


def flush():
    out = ['<path d="%s" fill="%s"/>' % (''.join(d), c) for c, d in PATHS.items()]
    PATHS.clear()
    return out


def frame(x0, y0, w, h):
    return '<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="none" stroke="%s" stroke-width="1"/>' % (
        x0, y0, w, h, GRID)


def outline(x, y, cell, colour=INK):
    return '<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="none" stroke="%s" stroke-width="1.1"/>' % (
        x + 0.5, y + 0.5, cell - 1, cell - 1, colour)


# ------------------------------------------------------------- fair pair

def fair_pair(seed, ticks, west, east):
    rng = random.Random(seed)
    half = ticks + max(west, east) + 8
    n = 2 * half + 1
    A = rng.getrandbits(n) & ~(1 << half)
    B = A | (1 << half)
    ra, rb = [A], [B]
    for _ in range(ticks):
        A, B = step(A), step(B)
        ra.append(A)
        rb.append(B)
    T = {0: 0}
    front = 0
    for t in range(1, ticks + 1):
        if ((ra[t] ^ rb[t]) >> (front - 1 + half)) & 1:
            front -= 1
            T[front] = t
    for j in range(1, east + 1):
        T[j] = j
    return ra, rb, T, half, front


def draw_warp():
    WEST, EAST, ROWS, UP = 45, 60, 130, 40
    ticks = 520
    seed = 20261204
    while True:
        ra, rb, T, half, front = fair_pair(seed, ticks, WEST, EAST)
        if front <= -WEST and T[-WEST] + ROWS - UP <= ticks:
            break
        seed += 1
    cell = 5.0
    cols = WEST + EAST + 1
    pw, ph = cols * cell, (ROWS + 1) * cell
    xa, xb, y0 = 70, 70 + pw + 90, 150
    W, H = xb + pw + 40, y0 + ph + 250
    o = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % PAPER]
    o.append(text(xa, 34, 'One flipped cell, read in ordinary time and in relative time', 20, weight='bold'))
    o.append(text(xa, 58, 'Two copies of one random row differ in a single cell (top, at the arrow). Grey: black cells of the first copy.', 13, MUTED))
    o.append(text(xa, 76, 'Red: cells where the two copies differ (dark where the first copy is black). Outlined: the first tick at which a column differs,', 13, MUTED))
    o.append(text(xa, 94, 'the tick it hears the news. What this picture is meant to show: sliding every column up by its own arrival tick makes the news reach a whole row at once.', 13, MUTED))

    def cell_colour(j, t):
        a = (ra[t] >> (j + half)) & 1
        d = ((ra[t] ^ rb[t]) >> (j + half)) & 1
        if d:
            return RED if a else PINK
        return GREY if a else None

    # panel A: ordinary rows
    o.append(text(xa, y0 - 30, 'A. Ordinary rows: one row is one tick', 15, weight='bold'))
    o.append(text(xa, y0 - 12, 'East the news is a straight ray, one column a tick. West it is a staircase that waits.', 12, MUTED))
    for t in range(ROWS + 1):
        o += runs(xa, y0 + t * cell, cell, [cell_colour(j, t) for j in range(-WEST, EAST + 1)])
    o += flush()
    for j in range(-WEST, EAST + 1):
        if T[j] <= ROWS:
            o.append(outline(xa + (j + WEST) * cell, y0 + T[j] * cell, cell))
    o.append(frame(xa, y0, pw, ph))
    xc = xa + WEST * cell + cell / 2
    o.append('<path d="M%.1f %.1f l-5 -9 l10 0 z" fill="%s"/>' % (xc, y0 - 1, INK))
    for t in (0, 50, 100):
        o.append(text(xa - 8, y0 + t * cell + 9, 'tick %d' % t, 11, MUTED, 'end'))
    # panel B: slid columns
    o.append(text(xb, y0 - 30, 'B. Relative time: one row is one age', 15, weight='bold'))
    o.append(text(xb, y0 - 12, 'The same cells. The outlined cells now lie on one row, age 0. No red can lie above it. Blank: before the first row.', 12, MUTED))
    for r in range(ROWS + 1):
        s = r - UP
        row = []
        for j in range(-WEST, EAST + 1):
            t = T[j] + s
            row.append(cell_colour(j, t) if 0 <= t <= ticks else None)
        o += runs(xb, y0 + r * cell, cell, row)
    o += flush()
    o.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="none" stroke="%s" stroke-width="1.3"/>' % (
        xb, y0 + UP * cell, pw, cell, INK))
    o.append(frame(xb, y0, pw, ph))
    for s in (-40, 0, 40, 80):
        o.append(text(xb - 8, y0 + (s + UP) * cell + 9, 'age %d' % s, 11, MUTED, 'end'))
    o.append(text(xb + pw + 6, y0 + UP * cell - 30, 'not', 11, MUTED))
    o.append(text(xb + pw + 6, y0 + UP * cell - 17, 'heard', 11, MUTED))
    o.append(text(xb + pw + 6, y0 + UP * cell - 4, 'yet', 11, MUTED))
    o.append(text(xb + pw + 6, y0 + UP * cell + 22, 'heard', 11, MUTED))
    # strip: the warp itself
    ys = y0 + ph + 60
    hs = 120.0
    tmax = max(T[j] for j in range(-WEST, EAST + 1))
    sc = hs / tmax
    o.append(text(xa, ys - 22, 'C. The warp: how many ticks each column waits for the news (the amount it is slid in B)', 15, weight='bold'))
    xs = xa
    for j in range(-WEST, EAST + 1):
        h = T[j] * sc
        o.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"/>' % (
            xs + (j + WEST) * cell + 0.5, ys + hs - h, cell - 1, h, RED if j < 0 else GREY))
    pts = ' '.join('%.1f,%.1f' % (xs + (j + WEST) * cell + cell / 2, ys + hs - abs(j) * sc) for j in range(-WEST, EAST + 1))
    o.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="1.6"/>' % (pts, INK))
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="1"/>' % (xs, ys + hs, xs + pw, ys + hs, GRID))
    o.append(text(xs + pw + 14, ys + 14, 'Black line: the fastest any news can travel, one column a tick.', 12, MUTED))
    o.append(text(xs + pw + 14, ys + 32, 'East (grey bars) the news keeps exactly to it, on every row whatever.', 12, MUTED))
    o.append(text(xs + pw + 14, ys + 50, 'West (red bars) it falls behind. The gap above the line is the lag:', 12, MUTED))
    o.append(text(xs + pw + 14, ys + 68, 'here %d ticks at column %d, against %d for the light line.' % (T[-WEST], -WEST, WEST), 12, MUTED))
    o.append(text(xs + pw + 14, ys + 86, 'The lag is a count of the ticks at which the front could not move:', 12, MUTED))
    o.append(text(xs + pw + 14, ys + 104, 'the cell ahead was black, or the front cell itself agreed again.', 12, MUTED))
    o.append(text(xs + pw + 14, ys + 122, 'Random seed of this row: %d.' % seed, 12, MUTED))
    o.append(text(xs, ys + hs + 16, 'column %d' % -WEST, 11, MUTED))
    o.append(text(xs + WEST * cell + cell / 2, ys + hs + 16, '0', 11, MUTED, 'middle'))
    o.append(text(xs + pw, ys + hs + 16, '+%d' % EAST, 11, MUTED, 'end'))
    o.append('</svg>')
    open(os.path.join(HERE, 'warp.svg'), 'w').write('\n'.join(o) + '\n')
    return seed, T[-WEST]


# ------------------------------------------------------------------ seed

def draw_seed():
    ticks = 2400
    WEST, EAST, ROWS, UP = 120, 44, 130, 60
    wheels = ticks // 2
    onset = seed_onsets(ticks, wheels)
    rows = [1 << ticks]
    for _ in range(ticks):
        rows.append(step(rows[-1]))
    use = int(0.6 * ticks)
    E = []
    j = 0
    for t in range(use):
        while j < wheels and onset[j] <= t:
            j += 1
        E.append(j)
    C = {0: 0}
    rec = 0
    for t in range(use):
        f = -t + E[t]
        while f < rec:
            rec -= 1
            C[-rec] = t
    assert -rec >= WEST and C[WEST] + ROWS - UP <= use

    def clock(j):
        return j if j >= 0 else C[-j]

    def colour(j, t):
        if t < 0 or abs(j) > t:
            return None
        if not (rows[t] >> (j + ticks)) & 1:
            return None
        w = j + t                              # wheel index
        return TEAL if (j < 0 and w < wheels and onset[w] <= t and w < E[t]) else INK

    def tint(j, t):
        """Pale wash for every cell (black or white) of a wheel that is settled for good."""
        if t < 0 or j >= 0 or -j > t:
            return None
        w = j + t
        return '#dcefeb' if (w < E[min(t, use - 1)]) else None

    cell = 4.0
    cols = WEST + EAST + 1
    pw, ph = cols * cell, (ROWS + 1) * cell
    xa, xb, y0 = 70, 70 + pw + 90, 168
    W, H = xb + pw + 40, y0 + ph + 60
    o = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % PAPER]
    o.append(text(xa, 34, 'The single black cell in its own relative time', 20, weight='bold'))
    o.append(text(xa, 58, 'Dark: black cells. Green wash: western wheels (diagonals parallel to the left edge) that have settled into their final repeating pattern,', 13, MUTED))
    o.append(text(xa, 76, 'measured to tick %d; their black cells are drawn green. Outlined: where each column leaves the settled side, and the right edge.' % ticks, 13, MUTED))
    o.append(text(xa, 94, 'What this picture is meant to show: the settled side ends on a jagged line that moves west about one column in four ticks,', 13, MUTED))
    o.append(text(xa, 112, 'and sliding each column up by its own clock lays that line and the right edge on one row.', 13, MUTED))
    o.append(text(xa, y0 - 30, 'A. Ordinary rows', 15, weight='bold'))
    o.append(text(xa, y0 - 12, 'Left of the outlined staircase every wheel only repeats. Right of it the pattern is still being made.', 12, MUTED))
    for t in range(ROWS + 1):
        o += runs(xa, y0 + t * cell, cell, [tint(j, t) for j in range(-WEST, EAST + 1)])
    o += flush()
    for t in range(ROWS + 1):
        o += runs(xa, y0 + t * cell, cell, [colour(j, t) for j in range(-WEST, EAST + 1)])
    o += flush()
    for j in range(-WEST, EAST + 1):
        if clock(j) <= ROWS:
            o.append(outline(xa + (j + WEST) * cell, y0 + clock(j) * cell, cell, RED))
    o.append(frame(xa, y0, pw, ph))
    for t in (0, 50, 100):
        o.append(text(xa - 8, y0 + t * cell + 8, 'tick %d' % t, 11, MUTED, 'end'))
    o.append(text(xb, y0 - 30, 'B. Relative time', 15, weight='bold'))
    o.append(text(xb, y0 - 12, 'Each column slid up by its clock. Above age 0: the settled side (blank: outside the triangle). Below: cells of one age.', 12, MUTED))
    for r in range(ROWS + 1):
        s = r - UP
        o += runs(xb, y0 + r * cell, cell, [tint(j, clock(j) + s) for j in range(-WEST, EAST + 1)])
    o += flush()
    for r in range(ROWS + 1):
        s = r - UP
        o += runs(xb, y0 + r * cell, cell, [colour(j, clock(j) + s) for j in range(-WEST, EAST + 1)])
    o += flush()
    o.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="none" stroke="%s" stroke-width="1.3"/>' % (
        xb, y0 + UP * cell, pw, cell, RED))
    o.append(frame(xb, y0, pw, ph))
    for s in (-60, -30, 0, 30, 60):
        o.append(text(xb - 8, y0 + (s + UP) * cell + 8, 'age %d' % s, 11, MUTED, 'end'))
    o.append(text(xa, y0 + ph + 24, 'Columns %d to +%d. West clock at column %d: tick %d (light would take %d).' % (
        -WEST, EAST, -WEST, C[WEST], WEST), 12, MUTED))
    o.append(text(xa, y0 + ph + 42, 'Green below age 0: the jagged line sometimes steps back east, and a column it had passed lies on settled wheels again for a while.', 12, MUTED))
    o.append('</svg>')
    open(os.path.join(HERE, 'seed-warp.svg'), 'w').write('\n'.join(o) + '\n')
    return C[WEST]


if __name__ == '__main__':
    print('warp.svg', draw_warp())
    print('seed-warp.svg', draw_seed())

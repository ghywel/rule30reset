#!/usr/bin/env python3
"""Draws gate.svg: the gate of the rhythm kick, none, kick, none (written after the K121 registration).

Panel A (two small grids, every cell computed for every filling of the sites further east, so a drawn cell is a
forced cell): the six-cell wall 000011 beside the alternating centre, and what sites 7 and 8 decide.
Panel B (one run by plain rule 30): an east that starts with three rings of the ether and then random cells.  The
tinted part is the ether still standing beside the centre; the random part eats into it; the rhythm ends at the
first gate tick where sites 7 and 8 are both white.

Usage:  claudeCloud_gate_picture.py gate.svg
"""
import sys, random, itertools

ETHER = [[1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0], [1, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1]]   # tick mod 4, site mod 7
INK, PAPER, GRID = '#27313b', '#fbfaf7', '#c8c4bc'
BLUE, RED, GREEN, TEAL, MUTED = '#1f6fd6', '#d1342f', '#2a7f4f', '#2a9d8f', '#55606b'


def run(cells, ticks):
    """cells: sites 1.. at an even tick (centre black).  Returns rows[t] = [centre] + sites 1.."""
    row = list(cells)
    out = []
    for t in range(ticks + 1):
        c = 1 if t % 2 == 0 else 0
        out.append([c] + row)
        ext = [c] + row + [0]
        row = [ext[i - 1] ^ (ext[i] | ext[i + 1]) for i in range(1, len(ext) - 1)]
    return out


def forced(gate_pairs, ticks, width):
    """Cells of sites 0..width-1 that take one value for every gate pair given and every filling of sites 9..20."""
    seen = None
    for a, b in gate_pairs:
        for fill in itertools.product((0, 1), repeat=12):
            h = run([0, 0, 0, 0, 1, 1, a, b] + list(fill), ticks)
            g = [r[:width] for r in h]
            if seen is None:
                seen = [[{v} for v in r] for r in g]
            else:
                for rs, r in zip(seen, g):
                    for s, v in zip(rs, r):
                        s.add(v)
    return [[(next(iter(s)) if len(s) == 1 else None) for s in rs] for rs in seen]


def text(x, y, s, size=14, weight='normal', fill=INK, anchor='start'):
    return '<text x="%.1f" y="%.1f" font-size="%d" font-weight="%s" fill="%s" text-anchor="%s">%s</text>' % (
        x, y, size, weight, fill, anchor, s)


def small_grid(cells, x0, y0, px, gate_label):
    out = []
    for t, r in enumerate(cells):
        for j, v in enumerate(r):
            x, y = x0 + px * j, y0 + px * t
            if v is None:
                out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="#e9e6df" stroke="%s" stroke-width="0.6"/>' % (
                    x, y, px, px, GRID))
            else:
                out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="%s" stroke-width="0.6"/>' % (
                    x, y, px, px, INK if v else PAPER, GRID))
        out.append(text(x0 - 8, y0 + px * t + px * 0.68, 'g' if t == 0 else 'g+%d' % t, 12, fill=MUTED, anchor='end'))
    for j in range(len(cells[0])):
        out.append(text(x0 + px * j + px / 2, y0 - 6, str(j), 12, fill=MUTED, anchor='middle'))
    out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="2"/>' % (
        x0, y0, px, px * len(cells), BLUE))
    out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="2.5"/>' % (
        x0 + px, y0, 6 * px, px, TEAL))
    return out


def main():
    out = sys.argv[1]
    # ---- panel A: forced cells ------------------------------------------------------------------------------
    shut = forced([(0, 1), (1, 0), (1, 1)], 4, 9)
    opened = forced([(0, 0)], 9, 9)
    assert [r[1:7] for r in shut] == [[0, 0, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0], [1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1],
                                      [0, 0, 0, 0, 1, 1]], 'gate shut: the wall must come back after four ticks'
    assert [opened[t][1] for t in (1, 3, 5, 7, 9)] == [1, 0, 1, 0, 0], 'gate open: kick, none, kick, none, then a missing kick'
    # ---- panel B: one run -----------------------------------------------------------------------------------
    rings, seed, lo, hi = 3, 20261204, 24, 30
    rng = random.Random(seed)
    while True:
        fill = [rng.getrandbits(1) for _ in range(4 * hi + 140)]
        cells = [0, 0, 0, 0, 1, 1, 1] * rings + fill
        h = run(cells, 4 * hi + 16)
        first = next((n for n in range(hi + 2) if h[4 * n][7] == 0 and h[4 * n][8] == 0), None)
        if first is not None and lo <= first <= hi:
            break
    T = 4 * first + 12
    WSHOW, PX = 78, 6
    grid = [r[:WSHOW] for r in h[:T + 1]]
    edge = []
    for t, r in enumerate(h[:T + 1]):
        f = next(j for j in range(1, len(r)) if r[j] != ETHER[t % 4][j % 7])
        edge.append(f)
    for n in range(first):
        assert grid[4 * n][1:7] == [0, 0, 0, 0, 1, 1], 'the wall stands at every gate tick before the gate opens'
    kicks = [grid[t][1] for t in range(1, T + 1, 2)]
    assert kicks[:2 * first + 4] == [1, 0] * (first + 2) and kicks[2 * first + 4] == 0, 'the rhythm must end as the lemma says'

    X0 = 100
    s = []
    s.append(text(X0 - 20, 34, 'The gate of the rhythm "kick, none, kick, none"', 22, 'bold'))
    s.append(text(X0 - 20, 58, 'A kick is a black cell at site 1 on an odd tick. Time runs downward. The centre column (site 0, '
                               'outlined in blue) is black on even ticks and white on odd ticks.', 14, fill=MUTED))
    # panel A
    YA, PA = 128, 24
    s.append(text(X0 - 20, 92, 'A. What sites 7 and 8 decide.  Every cell drawn black or white is forced; grey cells depend '
                               'on sites further east.', 16, 'bold'))
    xa1, xa2 = X0 + 10, X0 + 640
    s += small_grid(shut, xa1, YA, PA, 'shut')
    s += small_grid(opened, xa2, YA, PA, 'open')
    # gate markers on row g
    for x, colour in ((xa1, GREEN), (xa2, RED)):
        s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="3"/>' % (
            x + 7 * PA, YA, 2 * PA, PA, colour))
    # kick marks
    for (x, cells, rows) in ((xa1, shut, 5), (xa2, opened, 10)):
        for t in range(1, rows, 2):
            cy = YA + PA * t + PA / 2
            if cells[t][1]:
                s.append('<circle cx="%d" cy="%.1f" r="5" fill="%s"/>' % (x + PA + PA // 2, cy, BLUE))
    s.append('<circle cx="%d" cy="%.1f" r="8" fill="none" stroke="%s" stroke-width="2.5"/>' % (
        xa2 + PA + PA // 2, YA + PA * 9 + PA / 2, RED))
    ta = xa1 + 9 * PA + 22
    s += [text(ta, YA + 14, 'Gate shut: at tick g, sites 7 and 8', 14, 'bold', GREEN),
          text(ta, YA + 32, 'are not both white (green box; drawn', 14, 'bold', GREEN),
          text(ta, YA + 50, 'grey because either may be black).', 14, 'bold', GREEN),
          text(ta, YA + 76, 'Sites 1 to 6 (teal outline) hold white, white,', 14),
          text(ta, YA + 94, 'white, white, black, black at tick g.', 14),
          text(ta, YA + 120, 'Then: a kick at g+1 (blue dot), none at g+3,', 14),
          text(ta, YA + 138, 'and the same six cells again at g+4.', 14)]
    tb = xa2 + 9 * PA + 22
    s += [text(tb, YA + 14, 'Gate open: at tick g, sites 7 and 8', 14, 'bold', RED),
          text(tb, YA + 32, 'are both white.', 14, 'bold', RED),
          text(tb, YA + 56, 'A kick at g+1 and at g+5, none at', 14),
          text(tb, YA + 74, 'g+3 and g+7 as before, but the', 14),
          text(tb, YA + 92, 'kick due at g+9 is missing (red', 14),
          text(tb, YA + 110, 'ring): the rhythm has ended.', 14),
          text(tb, YA + 140, 'Nothing east of site 8 at tick g', 14),
          text(tb, YA + 158, 'can change any cell drawn here.', 14)]
    s.append(text(xa1 + 4.5 * PA, YA + 5 * PA + 22, 'site number above; tick at the left', 12, fill=MUTED, anchor='middle'))

    # panel B
    YB = YA + 10 * PA + 96
    s.append(text(X0 - 20, YB - 46, 'B. One run.  The east starts with three rings of the ether (21 cells), then %d random cells '
                                    '(seed %d).' % (len(fill), seed), 16, 'bold'))
    s.append(text(X0 - 20, YB - 24, 'Tinted: the ether still standing beside the centre (every cell west of the first cell '
                                    'that differs from the ether).  Sites 0 to %d, ticks 0 to %d.' % (WSHOW - 1, T), 14, fill=MUTED))
    s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="%s" stroke-width="1"/>' % (
        X0, YB, PX * WSHOW, PX * (T + 1), PAPER, GRID))
    for t, r in enumerate(grid):
        i = 0
        while i < len(r):
            if r[i]:
                j = i
                while j < len(r) and r[j]:
                    j += 1
                s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s"/>' % (X0 + PX * i, YB + PX * t, PX * (j - i), PX, INK))
                i = j
            else:
                i += 1
        w = min(edge[t], WSHOW)
        s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" fill-opacity="0.34"/>' % (X0, YB + PX * t, PX * w, PX, TEAL))
    s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="1.5"/>' % (
        X0, YB, PX, PX * (T + 1), BLUE))
    # gate outlines and period labels
    for n in range(first + 1):
        y = YB + PX * 4 * n
        colour, wd = (RED, 2.5) if n == first else (GREEN, 1.2)
        s.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s" stroke-width="%s"/>' % (
            X0 + 7 * PX, y, 2 * PX, PX, colour, wd))
        if n % 4 == 0 or n == first:
            s.append(text(X0 - 30, y + PX, 'tick %d' % (4 * n), 11, fill=MUTED, anchor='end'))
    # kick marks left of the panel
    for i, k in enumerate(kicks):
        t = 2 * i + 1
        cy = YB + PX * t + PX / 2
        if k:
            s.append('<circle cx="%d" cy="%.1f" r="2.6" fill="%s"/>' % (X0 - 12, cy, BLUE))
    tmiss = 4 * first + 9
    s.append('<circle cx="%d" cy="%.1f" r="5" fill="none" stroke="%s" stroke-width="2"/>' % (X0 - 12, YB + PX * tmiss + PX / 2, RED))
    # annotations to the right
    xr = X0 + PX * WSHOW + 24
    yopen = YB + PX * 4 * first
    notes = [
        (YB + 12, INK, ['Tick 0: three rings of the ether, 0000111 repeated', '(sites 1 to 21), then random cells.']),
        (YB + 84, INK, ['Blue dots at the left: the kicks. One every four ticks', 'while the gate stays shut: kick, none, kick, none.']),
        (YB + 156, GREEN, ['Green boxes: sites 7 and 8 at every fourth tick.', 'While they are not both white the wall of six cells', 'returns four ticks later (panel A, left).']),
        (YB + 250, TEAL, ['The tinted ether is eaten from the east, in steps:', 'its edge holds for a while, loses a ring, and can', 'win ground back before losing it again.']),
        (yopen - 30, RED, ['Tick %d: sites 7 and 8 are both white (red box).' % (4 * first), 'The gate opens %d periods after the start.' % first]),
        (yopen + 44, RED, ['Tick %d (red ring): the kick that was due is missing.' % tmiss, 'The kick word of this east is', '(kick, none) %d times, then none.' % (first + 2)]),
    ]
    for y, colour, lines in notes:
        for k, line in enumerate(lines):
            s.append(text(xr, y + 18 * k, line, 14, 'bold' if k == 0 and colour != INK else 'normal', colour if k == 0 else INK))
    s.append('<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="%s" stroke-width="1.2"/>' % (
        X0 + 9 * PX + 2, yopen + PX // 2, xr - 6, yopen - 34, RED))
    yb = YB + PX * (T + 1)
    s += [text(X0 - 20, yb + 30, 'What the picture is meant to show: the rhythm lasts exactly as long as the wall of six cells, '
                                 'and the wall lasts exactly until sites 7 and 8 are both white', 14),
          text(X0 - 20, yb + 50, 'at a fourth tick. More rings of ether in front make that moment later (table in the note), '
                                 'but in every size tried some random easts still reach it.', 14),
          text(X0 - 20, yb + 70, 'Open step: prove that it can always still be reached, however many rings stand in front.', 14, 'bold')]
    W = 1240
    H = yb + 96
    head = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" '
            'font-family="Helvetica, Arial, sans-serif">' % (W, H, W, H),
            '<rect width="100%" height="100%" fill="#ffffff"/>']
    open(out, 'w').write('\n'.join(head + s + ['</svg>']) + '\n')
    print('wrote', out, '; gate first opens at period', first, '; ether edge at gate ticks:',
          [edge[4 * n] for n in range(first + 1)])


if __name__ == '__main__':
    main()

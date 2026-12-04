#!/usr/bin/env python3
"""Draws two-tail-rows.svg: two whole rows whose centre alternates for ever, run by plain rule 30.

Top panel: the east is the kit's travelling wave (34-cell tiles moving east one cell per tick) carrying the
Thue-Morse message; the west is the one west that keeps the centre alternating.  Cells that change when the message
is replaced by its complement are tinted: they stay east of the diagonal through site 1, so the centre and the west
never learn the message.
Bottom panel (control): the east starts with a lock (five black cells, nineteen white); the west is periodic.

Usage:  claudeCloud_two_tail_picture.py two-tail-rows.svg
"""
import sys
import claudeCloud_two_tail_rows as rows

WSHOW, ESHOW, T, PX = 110, 180, 110, 4


def whole_row(east_bits):
    """The west that matches `east_bits`, and the full run.  Returns grid[t][i], i = site + WSHOW."""
    need_w = WSHOW + T + 2
    N = (need_w + 1) // 2 + 1
    assert len(east_bits) >= max(2 * N + 2, ESHOW + T + 2)
    u = rows.kick_word(east_bits, N)
    w = rows.west_from_kicks(u, N)
    west = [(w >> (k - 1)) & 1 for k in range(1, 2 * N + 1)]
    row = west[::-1] + [1] + [int(c) for c in east_bits]
    c = len(west)
    grid = []
    for t in range(T):
        assert row[c] == (1 if t % 2 == 0 else 0), 'the centre must alternate'
        grid.append(row[c - WSHOW:c + ESHOW + 1])
        row = [0] + [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(row) - 1)] + [0]
    return grid, west


def panel(grid, x0, y0, tint=None):
    out = ['<rect x="%d" y="%d" width="%d" height="%d" fill="#fbfaf7" stroke="#c8c4bc" stroke-width="1"/>' % (
        x0, y0, PX * (WSHOW + ESHOW + 1), PX * T)]
    for t, r in enumerate(grid):
        i = 0
        while i < len(r):
            if r[i]:
                j = i
                while j < len(r) and r[j]:
                    j += 1
                out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="#27313b"/>' % (
                    x0 + PX * i, y0 + PX * t, PX * (j - i), PX))
                i = j
            else:
                i += 1
        if tint:
            i = 0
            d = tint[t]
            while i < len(d):
                if d[i]:
                    j = i
                    while j < len(d) and d[j]:
                        j += 1
                    out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="#f08a24" fill-opacity="0.62"/>' % (
                        x0 + PX * i, y0 + PX * t, PX * (j - i), PX))
                    i = j
                else:
                    i += 1
    cx = x0 + PX * WSHOW
    out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="#1f6fd6" stroke-width="1.5"/>' % (
        cx, y0, PX, PX * T))
    return out


def text(x, y, s, size=14, weight='normal', fill='#27313b', anchor='start'):
    return '<text x="%d" y="%d" font-size="%d" font-weight="%s" fill="%s" text-anchor="%s">%s</text>' % (
        x, y, size, weight, fill, anchor, s)


def main():
    out = sys.argv[1]
    width = ESHOW + T + 300
    east_a = rows.wave_east(rows.thue_morse, width)
    east_b = rows.wave_east(lambda q: 1 - rows.thue_morse(q), width)
    grid_a, west_a = whole_row(east_a)
    grid_b, west_b = whole_row(east_b)
    assert west_a == west_b, 'the two messages must share one west'
    diff = [[x ^ y for x, y in zip(ra, rb)] for ra, rb in zip(grid_a, grid_b)]
    leftmost = min(i - WSHOW - t for t, d in enumerate(diff) for i, v in enumerate(d) if v)
    assert leftmost >= 1, 'a difference crossed the diagonal through site 1'
    lock = '11111' + '0' * 19
    east_c = (lock + rows.tm_east(width))[:width]
    grid_c, west_c = whole_row(east_c)
    assert all(west_c[k] == west_c[k + 7] for k in range(len(west_c) - 7)), 'the lock row has a west of period 7'

    W = PX * (WSHOW + ESHOW + 1)
    X0, Y1 = 40, 96
    Y2 = Y1 + PX * T + 150
    H = Y2 + PX * T + 96
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" '
         'font-family="Helvetica, Arial, sans-serif">' % (W + 80, H, W + 80, H),
         '<rect width="100%" height="100%" fill="#ffffff"/>',
         text(X0, 34, 'Two rows whose centre alternates for ever', 22, 'bold'),
         text(X0, 58, 'Each panel is one whole row run by rule 30: time runs downward, 110 ticks; sites -110 to +180. '
                      'The centre column is outlined in blue.', 14, fill='#55606b'),
         text(X0, 84, 'A. Wave east carrying the Thue-Morse message (not periodic), with the west that matches it', 16, 'bold')]
    s += panel(grid_a, X0, Y1, diff)
    cx = X0 + PX * WSHOW
    # the diagonal through site 1
    for colour, wd, dash in (('#ffffff', 4.5, ''), ('#1f6fd6', 2.2, ' stroke-dasharray="9 5"')):
        s.append('<line x1="%d" y1="%d" x2="%d" y2="%d" stroke="%s" stroke-width="%s"%s/>' % (
            cx + PX, Y1, cx + PX + PX * T, Y1 + PX * T, colour, wd, dash))
    ya = Y1 + PX * T
    s += [text(X0, ya + 22, 'west: no period found (see the note)', 14, fill='#55606b'),
          text(cx + PX // 2, ya + 22, 'centre', 14, fill='#1f6fd6', anchor='middle'),
          text(cx + 60, ya + 22, 'east: 34-cell tiles moving east one cell per tick', 14, fill='#55606b'),
          '<rect x="%d" y="%d" width="14" height="14" fill="#f08a24" fill-opacity="0.62" stroke="#c96d12"/>' % (X0, ya + 38),
          text(X0 + 22, ya + 50, 'orange: cells that change when the message is replaced by its complement. '
                                 'None lies west of the dashed diagonal through site 1,', 14),
          text(X0 + 22, ya + 70, 'so the centre and the whole west are the same for every message: '
                                 'an east that never repeats costs the west nothing.', 14),
          text(X0, Y2 - 12, 'B. Control: an east that starts with a lock (five black cells, nineteen white), '
                            'then Thue-Morse; the matching west repeats every 7 cells', 16, 'bold')]
    s += panel(grid_c, X0, Y2)
    yb = Y2 + PX * T
    s += [text(X0, yb + 22, 'west: 1011111 repeated for ever (read from the centre outward)', 14, fill='#55606b'),
          text(cx + 60, yb + 22, 'east: the first 13 columns settle into a wall; nothing east of it reaches the centre', 14, fill='#55606b'),
          text(X0, yb + 52, 'Both rows keep their centre black, white, black, white for all time. Row B has a periodic west. '
                            'Whether the west of row A ever becomes periodic is the open step:', 14),
          text(X0, yb + 72, 'if it does not, row A is a row with both tails aperiodic and an alternating centre.', 14),
          '</svg>']
    open(out, 'w').write('\n'.join(s) + '\n')
    print('wrote', out, '; leftmost changed cell is on diagonal j - t =', leftmost)


if __name__ == '__main__':
    main()

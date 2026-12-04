#!/usr/bin/env python3
"""claudeCloud_clock_chart.py: two charts from the runs of K123 (results/clocks.json, results/seed-long.json).

  python3 claudeCloud_clock_chart.py      writes clock-chart.svg beside this file

Left: the share of cells that differ at each age, west and east of the flip, on fair random rows. It is meant to
show that in relative time the eastern side is featureless from age 1 while the western side rings.
Right: how many extra ticks the western front waits before its next site, on fair rows and for the line where the
settled wheels of the single black cell end. It is meant to show that the two clocks keep the same waits.
Colours are slots 1 to 4 of the default categorical palette of the chart method used here, checked with its
validator on this surface; every series is also named in words beside its marks, and the numbers are tabled.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
INK, PAPER, GRID, MUTED = '#27313b', '#fbfaf7', '#dedad2', '#55606b'
EAST, WEST, FAIR, CELL = '#2a78d6', '#eb6834', '#1baf7a', '#eda100'
FONT = 'Helvetica, Arial, sans-serif'


def text(x, y, s, size=12, fill=INK, anchor='start', weight='normal'):
    s = str(s).replace('&', '&amp;').replace('<', '&lt;')
    return '<text x="%.1f" y="%.1f" font-family="%s" font-size="%d" fill="%s" text-anchor="%s" font-weight="%s">%s</text>' % (
        x, y, FONT, size, fill, anchor, weight, s)


def main():
    clocks = json.load(open(os.path.join(HERE, 'results', 'clocks.json')))
    seed = json.load(open(os.path.join(HERE, 'results', 'seed-long.json')))
    west = clocks['west damage by age']
    east = clocks['east damage by age']
    wf = clocks['wait distribution (extra ticks: share)']
    ws = seed['wait distribution (extra ticks: share)']
    W, H = 1240, 600
    o = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (W, H, W, H),
         '<rect width="100%%" height="100%%" fill="%s"/>' % PAPER]
    o.append(text(60, 34, 'What the synchronised rows look like, and the clock that makes them', 20, weight='bold'))
    o.append(text(60, 56, '%s fair random rows, %s ticks each (run B), and the single black cell to tick %s (the longer follow-up to run D).' % (
        format(clocks['pairs'], ','), format(clocks['ticks'], ','), format(seed['ticks'], ',')), 13, MUTED))
    # ---- left chart
    x0, y0, pw, ph = 80, 130, 600, 330
    n = len(west) - 1
    o.append(text(x0, y0 - 34, 'A. Share of cells that differ, by age since the news arrived', 15, weight='bold'))
    o.append(text(x0, y0 - 16, 'Age 0 is the tick a column first hears the flip: there every cell differs, on both sides.', 12, MUTED))

    def X(a):
        return x0 + pw * a / n

    def Y(v):
        return y0 + ph * (1 - v)
    for v in (0, 0.25, 0.5, 0.75, 1):
        o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="1"/>' % (x0, Y(v), x0 + pw, Y(v), GRID))
        o.append(text(x0 - 8, Y(v) + 4, '%g' % v, 11, MUTED, 'end'))
    for a in range(0, n + 1, 8):
        o.append(text(X(a), y0 + ph + 18, a, 11, MUTED, 'middle'))
    o.append(text(x0 + pw / 2, y0 + ph + 38, 'age (ticks since the column first differed)', 12, MUTED, 'middle'))
    for series, colour, name in ((east, EAST, 'east of the flip'), (west, WEST, 'west of the flip')):
        pts = ' '.join('%.1f,%.1f' % (X(a), Y(v)) for a, v in enumerate(series))
        o.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="2" stroke-linejoin="round"/>' % (pts, colour))
        for a, v in enumerate(series):
            r = 4 if a <= 8 else 2
            o.append('<circle cx="%.1f" cy="%.1f" r="%d" fill="%s" stroke="%s" stroke-width="%s"><title>%s, age %d: %.4f</title></circle>' % (
                X(a), Y(v), r, colour, PAPER, '2' if a <= 8 else '0', name, a, v))
    # direct labels and the few values worth reading
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="3"/>' % (X(30), Y(0.90), X(33), Y(0.90), WEST))
    o.append(text(X(33) + 6, Y(0.90) + 4, 'west of the flip: rings, then climbs slowly', 12))
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="3"/>' % (X(30), Y(0.82), X(33), Y(0.82), EAST))
    o.append(text(X(33) + 6, Y(0.82) + 4, 'east of the flip: one half from age 1', 12))
    o.append(text(X(1) + 9, Y(west[1]) + 14, 'age 1: %.3f' % west[1], 11))
    o.append(text(X(2) + 9, Y(west[2]) - 6, 'age 2: %.3f' % west[2], 11))
    o.append(text(X(4) + 8, Y(west[4]) - 8, 'age 4: %.3f' % west[4], 11))
    o.append(text(X(34), Y(0.5) + 26, 'west: %.3f at age 18, %.3f at age %d' % (west[18], west[n], n), 11))
    # ---- right chart
    x1, pw2 = 780, 400
    kmax = 8
    o.append(text(x1, y0 - 34, 'B. Extra ticks the western front waits before its next site', 15, weight='bold'))
    o.append(text(x1, y0 - 16, 'Share of passages. 0 means the front moves on at once.', 12, MUTED))
    vmax = 0.55

    def Y2(v):
        return y0 + ph * (1 - v / vmax)
    for v in (0, 0.1, 0.2, 0.3, 0.4, 0.5):
        o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="1"/>' % (x1, Y2(v), x1 + pw2, Y2(v), GRID))
        o.append(text(x1 - 8, Y2(v) + 4, '%g' % v, 11, MUTED, 'end'))
    slot = pw2 / (kmax + 1)
    bw = 14
    for k in range(kmax + 1):
        cx = x1 + slot * (k + 0.5)
        for i, (vals, colour, name) in enumerate(((wf, FAIR, 'fair rows'), (ws, CELL, 'single black cell'))):
            v = vals[str(k)]
            bx = cx - bw - 1 + i * (bw + 2)
            top = Y2(v)
            h = y0 + ph - top
            r = min(4, h)
            o.append('<path d="M%.1f %.1fv%.1fq0 %.1f %.1f %.1fh%.1fq%.1f 0 %.1f %.1fv%.1fz" fill="%s"><title>%s, %d extra ticks: %.4f</title></path>' % (
                bx, y0 + ph, -(h - r), -r, r, -r, bw - 2 * r, r, r, r, h - r, colour, name, k, v))
        o.append(text(cx, y0 + ph + 18, k, 11, MUTED, 'middle'))
    o.append(text(x1 + pw2 / 2, y0 + ph + 38, 'extra ticks waited', 12, MUTED, 'middle'))
    o.append('<rect x="%.1f" y="%.1f" width="14" height="10" rx="2" fill="%s"/>' % (x1 + 150, y0 + 22, FAIR))
    o.append(text(x1 + 170, y0 + 31, 'one flip on a fair random row', 12))
    o.append('<rect x="%.1f" y="%.1f" width="14" height="10" rx="2" fill="%s"/>' % (x1 + 150, y0 + 42, CELL))
    o.append(text(x1 + 170, y0 + 51, 'the single black cell: where its settled wheels end', 12))
    # ---- table under the charts
    ty = y0 + ph + 70
    o.append(text(80, ty, 'The numbers', 13, weight='bold'))
    o.append(text(80, ty + 20, 'Differ, west, ages 0 to 8: ' + '  '.join('%.3f' % v for v in west[:9]), 12, MUTED))
    o.append(text(80, ty + 38, 'Differ, east, ages 0 to 8: ' + '  '.join('%.3f' % v for v in east[:9]), 12, MUTED))
    o.append(text(780, ty + 20, 'Waits 0 to 8, fair rows: ' + '  '.join('%.3f' % wf[str(k)] for k in range(9)), 12, MUTED))
    o.append(text(780, ty + 38, 'Waits 0 to 8, single cell: ' + '  '.join('%.3f' % ws[str(k)] for k in range(9)), 12, MUTED))
    o.append('</svg>')
    open(os.path.join(HERE, 'clock-chart.svg'), 'w').write('\n'.join(o) + '\n')


if __name__ == '__main__':
    main()

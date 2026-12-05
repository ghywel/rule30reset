#!/usr/bin/env python3
"""claudeCloud_centre_pictures.py: the centre column in relative time (ledger K126-K127).

  python3 claudeCloud_centre_pictures.py        writes centre-wheels.svg and doors.svg beside this file
                                                (doors.svg reads doors-results.json, the frozen run of K126)

centre-wheels.svg  The single black cell drawn in wheel coordinates: tick t runs down, wheel w = site + t runs right,
                   so each wheel is a vertical line and the light cone's right edge is the line w = 2t.  Settled cells
                   (wheels below the settling line, already in their final repeating phase) are tinted green.  The
                   centre column is the red diagonal w = t.  Orange lines: the western edge of the news from one extra
                   black cell at +n (n = 3 ... 90), drawn as the wheel it sits on; it can only stay or move right.
                   Where the centre's diagonal catches an edge, the centre first hears that flip (dots): always on
                   the tick after a white centre cell.
doors.svg          From the frozen run: (a) which centre ticks are doors, and how many of the flips +3 ... +4096 come
                   in through each; (b) the first-hearing tick T divided by n, for n from 3 to 131,072; (c) how many
                   distinct first-hearing ticks the first N flips use.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
INK, PAPER, GRID = '#27313b', '#fbfaf7', '#c8c4bc'
GREY, RED, PINK, TEAL, MUTED, ORANGE = '#b4bac2', '#b3261e', '#ef8f86', '#2a9d8f', '#55606b', '#e07a1f'
FONT = 'Helvetica, Arial, sans-serif'


def text(x, y, s, size=13, fill=INK, anchor='start', weight='normal', halo=False):
    s = s.replace('&', '&amp;').replace('<', '&lt;')
    h = ' stroke="%s" stroke-width="3.5" paint-order="stroke"' % PAPER if halo else ''
    return ('<text x="%.1f" y="%.1f" font-family="%s" font-size="%d" fill="%s" text-anchor="%s" '
            'font-weight="%s"%s>%s</text>' % (x, y, FONT, size, fill, anchor, weight, h, s))


def ws(r):
    return (r << 2) ^ ((r << 1) | r)


def seed_rows(T):
    rows, r = [], 1
    for _ in range(T + 1):
        rows.append(r)
        r = ws(r)
    return rows


def centre_wheels():
    H, LAG, TT = 200, 64, 4096
    rows = seed_rows(TT)
    ag = rows[TT] ^ rows[TT - LAG]
    p = (ag & -ag).bit_length() - 1
    assert p > 2 * H
    mask = (1 << p) - 1

    def final(t):              # the final phase of every certified wheel at tick t
        tt = TT - LAG + ((t - (TT - LAG)) % LAG)
        return rows[tt] & mask
    settle = []                # lowest wheel disagreeing with its final phase at tick t
    for t in range(H + 1):
        d = (rows[t] ^ final(t)) & mask
        settle.append((d & -d).bit_length() - 1 if d else p)
    W = 2 * H + 1
    # cells as run-length boxes in cell units, one path per colour; unsettled white is the background
    col = {'b': INK, 'sb': '#2a8278', 'sw': '#d6ece8', 'out': '#f3f1ec'}
    paths = {k: [] for k in col}
    for t in range(H + 1):
        kinds = []
        for w in range(min(W, 2 * t + 1)):
            v = (rows[t] >> w) & 1
            k = ('s' if w < settle[t] else '') + ('b' if v else 'w')
            kinds.append(k if k in col else None)
        if 2 * t + 1 < W:
            paths['out'].append('M%d %dh%dv1h-%dz' % (2 * t + 1, t, W - 2 * t - 1, W - 2 * t - 1))
        i = 0
        while i < len(kinds):
            j = i
            while j < len(kinds) and kinds[j] == kinds[i]:
                j += 1
            if kinds[i]:
                paths[kinds[i]].append('M%d %dh%dv1h-%dz' % (i, t, j - i, j - i))
            i = j
    cell = 2.3
    x0, y0 = 60, 136
    pw, ph = W * cell, (H + 1) * cell
    o = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (
        x0 + pw + 40, y0 + ph + 110, x0 + pw + 40, y0 + ph + 110),
        '<rect width="100%" height="100%" fill="{}"/>'.format(PAPER),
        text(x0, 34, 'The centre column in relative time: the single black cell in wheel coordinates', 18, weight='bold'),
        text(x0, 58, 'Tick t runs down; wheel w = site + t runs right, so every wheel is a vertical line. Green: wheels '
             'already settled into their final repeating phase.', 12, MUTED),
        text(x0, 76, 'Red diagonal: the centre column (wheel t read at tick t). Orange: the western edge of the news from '
             'one extra black cell at +n, n = 3 ... 90.', 12, MUTED),
        text(x0, 94, 'An edge never moves to a lower wheel; in the empty east it keeps its wheel (light speed). The centre '
             'first hears a flip where its diagonal catches', 12, MUTED),
        text(x0, 112, 'the edge (dots, labelled with the tick), always on the tick after a white centre cell.', 12, MUTED),
        '<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="#ffffff"/>' % (x0, y0, pw, ph),
        '<g transform="translate(%.1f %.1f) scale(%.2f)" shape-rendering="crispEdges">' % (x0, y0, cell)]
    for k, c in col.items():
        o.append('<path d="%s" fill="%s"/>' % (''.join(paths[k]), c))
    o.append('</g>')
    # news edges
    doors = {}
    for n in range(3, 91):
        y = 1 | (1 << n)
        pts = []
        T = None
        for t in range(H + 1):
            d = y ^ rows[t]
            E = (d & -d).bit_length() - 1
            pts.append((E, t))
            if E <= t:
                T = t
                break
            y = ws(y)
        path = 'M%.1f %.1f' % (x0 + (pts[0][0] + 0.5) * cell, y0 + pts[0][1] * cell)
        for (E, t) in pts[1:]:
            path += 'V%.1fH%.1f' % (y0 + t * cell, x0 + (E + 0.5) * cell)
        path += 'V%.1f' % (y0 + (pts[-1][1] + 1) * cell)
        o.append('<path d="%s" fill="none" stroke="%s" stroke-width="1.4" stroke-opacity="0.75"/>' % (path, ORANGE))
        if T is not None:
            doors[T] = doors.get(T, 0) + 1
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="2.6"/>' % (
        x0, y0, x0 + (H + 1) * cell, y0 + (H + 1) * cell, RED))
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="1.2" stroke-dasharray="4 3"/>' % (
        x0, y0, x0 + W * cell, y0 + (H + 0.5) * cell, MUTED))
    sx = [x0 + (settle[t] + 0.5) * cell for t in range(H + 1)]
    o.append('<path d="M%s" fill="none" stroke="%s" stroke-width="1.6"/>' % (
        ' L'.join('%.1f %.1f' % (sx[t], y0 + (t + 0.5) * cell) for t in range(H + 1)), TEAL))
    for T, k in sorted(doors.items()):
        cx, cy = x0 + (T + 0.5) * cell, y0 + (T + 0.5) * cell
        o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s" stroke="%s" stroke-width="1.5"/>' % (
            cx, cy, 3 + 1.2 * math.sqrt(k), ORANGE, PAPER))
        o.append(text(cx + 7 + 1.2 * math.sqrt(k), cy - 4, '%d' % T, 11, INK, 'start', 'bold', True))
    # labels
    o.append(text(x0 + (H * 0.55) * cell + 6, y0 + (H * 0.55) * cell - 4, 'centre: w = t', 12, RED))
    o.append(text(x0 + (2 * H * 0.5) * cell + 10, y0 + (H * 0.5) * cell - 6, 'light cone: w = 2t', 12, MUTED))
    o.append(text(sx[H] - 6, y0 + ph + 16, 'settling line', 12, TEAL, 'end'))
    for w in range(0, W, 50):
        o.append(text(x0 + (w + 0.5) * cell, y0 + ph + 32, str(w), 10, MUTED, 'middle'))
    o.append(text(x0 + pw / 2, y0 + ph + 50, 'wheel w = site + tick', 12, MUTED, 'middle'))
    for t in range(0, H + 1, 50):
        o.append(text(x0 - 6, y0 + (t + 0.5) * cell + 4, str(t), 10, MUTED, 'end'))
    o.append(text(x0 - 40, y0 - 8, 'tick', 12, MUTED))
    o.append(text(x0, y0 + ph + 76, 'Numbers beside the dots: the first-hearing tick. Dot area grows with the number of '
                  'flips (of +3 ... +90) heard first at that tick.', 12, MUTED))
    o.append('</svg>')
    open(os.path.join(HERE, 'centre-wheels.svg'), 'w').write('\n'.join(o))
    return doors


def doors_svg():
    rows_ = json.load(open(os.path.join(HERE, 'doors-results.json')))['rows']
    main = [r for r in rows_ if r[0] <= 4096]
    extra = [r for r in rows_ if r[0] > 4096]
    heard = [r for r in main if r[1] > 0]
    TT = max(r[1] for r in heard) + 2
    srows = seed_rows(TT)
    cc = [(srows[t] >> t) & 1 for t in range(TT + 1)]
    count = {}
    for r in heard:
        count[r[1]] = count.get(r[1], 0) + 1
    o = []
    Wd, x0 = 1000, 70
    o.append(text(x0, 34, 'What the seed\'s centre hears from its east: doors, horizon, and shared openings', 18,
                  weight='bold'))
    o.append(text(x0, 56, 'Frozen run of K126: one extra black cell at +n, n = 1 ... 4096 and 37 larger n up to 131,072. '
                  'T = first tick at which the centre differs.', 12, MUTED))
    # (a) doors along the centre column, first 600 ticks
    ya, ha, L = 90, 150, 600
    cw = (Wd - x0 - 20) / L
    o.append(text(x0, ya, '(a) Centre column, ticks 0 ... 599 (black and white squares), with a bar at every first-hearing '
                  'tick: its height is the number of flips of +3 ... +4096 first heard there (log scale).', 12))
    base = ya + 20 + ha
    mx = max(count.values())
    for t in range(L):
        k = count.get(t, 0)
        if k:
            h = ha * math.log10(1 + k) / math.log10(1 + mx)
            o.append('<rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s"/>' % (
                x0 + t * cw, base - h, max(cw, 1.2), h, ORANGE))
    for t in range(L):
        o.append('<rect x="%.2f" y="%.2f" width="%.2f" height="8" fill="%s" stroke="%s" stroke-width="0.2"/>' % (
            x0 + t * cw, base + 3, cw, INK if cc[t] else '#ffffff', GRID))
    for t in range(0, L + 1, 100):
        o.append(text(x0 + t * cw, base + 26, str(t), 10, MUTED, 'middle'))
    for k in [1, 10, 100, 1000]:
        if k <= mx:
            h = ha * math.log10(1 + k) / math.log10(1 + mx)
            o.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="0.6"/>' % (
                x0 - 4, base - h, Wd - 20, base - h, GRID))
            o.append(text(x0 - 6, base - h + 4, str(k), 10, MUTED, 'end'))
    nd = len(count)
    o.append(text(x0, base + 46, '%d flips heard, through %d distinct ticks; every bar stands on the tick after a white '
                  'centre square (the door law).' % (len(heard), nd), 12, MUTED))
    # (b) T/n against n, log x
    yb, hb = base + 90, 230
    o.append(text(x0, yb - 14, '(b) T / n against n (log scale). Grey: n = 3 ... 4096. Red: the 37 larger flips.', 12))
    lx0, lx1 = math.log10(3), math.log10(140000)
    ymin, ymax = 0.8, 4.6
    px = lambda n: x0 + (math.log10(n) - lx0) / (lx1 - lx0) * (Wd - x0 - 20)
    py = lambda v: yb + hb - (v - ymin) / (ymax - ymin) * hb
    o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s"/>' % (x0, yb, Wd - x0 - 20, hb, GRID))
    for v in [1, 2, 3, 4]:
        o.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="0.6"/>' % (
            x0, py(v), Wd - 20, py(v), GRID))
        o.append(text(x0 - 6, py(v) + 4, str(v), 10, MUTED, 'end'))
    for n in [10, 100, 1000, 10000, 100000]:
        o.append(text(px(n), yb + hb + 16, '{:,}'.format(n), 10, MUTED, 'middle'))
    rnd = 0.5 + 0.5 / 0.2428
    o.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="1.2" stroke-dasharray="5 3"/>' % (
        x0, py(rnd), Wd - 20, py(rnd), MUTED))
    o.append(text(x0 + 330, py(4.3), 'dashed: %.2f, the value if the news crossed the seed\'s east at the random-row '
                  'damage speed 0.2428' % rnd, 11, MUTED))
    o.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="1.2"/>' % (
        x0, py(1), Wd - 20, py(1), INK))
    o.append(text(Wd - 24, py(1) + 14, 'floor: T is never below n (wheel coordinates)', 11, INK, 'end'))
    for r in heard:
        v = r[1] / r[0]
        if ymin <= v <= ymax:
            o.append('<circle cx="%.1f" cy="%.1f" r="1.1" fill="%s"/>' % (px(r[0]), py(v), GREY))
    for r in extra:
        if r[1] > 0:
            o.append('<circle cx="%.1f" cy="%.1f" r="3.2" fill="%s" stroke="%s" stroke-width="1"/>' % (
                px(r[0]), py(r[1] / r[0]), RED, PAPER))
    # (c) distinct first-hearing ticks among flips 3..N
    yc, hc = yb + hb + 70, 200
    o.append(text(x0, yc - 14, '(c) How many distinct first-hearing ticks the flips +3 ... +N use (log-log). '
                  'Dashed: slope one half.', 12))
    seen, pts = set(), []
    for r in sorted(heard):
        seen.add(r[1])
        pts.append((r[0], len(seen)))
    qx = lambda n: x0 + (math.log10(n) - lx0) / (math.log10(4096) - lx0) * (Wd - x0 - 20)
    qy = lambda v: yc + hc - (math.log10(v) / math.log10(1000)) * hc
    o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="%s"/>' % (x0, yc, Wd - x0 - 20, hc, GRID))
    for v in [1, 10, 100, 1000]:
        o.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="0.6"/>' % (
            x0, qy(v), Wd - 20, qy(v), GRID))
        o.append(text(x0 - 6, qy(v) + 4, str(v), 10, MUTED, 'end'))
    for n in [10, 100, 1000, 4096]:
        o.append(text(qx(n), yc + hc + 16, '{:,}'.format(n), 10, MUTED, 'middle'))
    o.append('<path d="M%s" fill="none" stroke="%s" stroke-width="2"/>' % (
        ' L'.join('%.1f %.1f' % (qx(n), qy(v)) for n, v in pts), ORANGE))
    a = pts[-1][1] / math.sqrt(pts[-1][0])
    o.append('<path d="M%s" fill="none" stroke="%s" stroke-width="1.2" stroke-dasharray="5 3"/>' % (
        ' L'.join('%.1f %.1f' % (qx(n), qy(a * math.sqrt(n))) for n in [3, 10, 30, 100, 300, 1000, 4096]), MUTED))
    o.append(text(qx(4096) - 4, qy(pts[-1][1]) - 8, '%d distinct ticks for %d flips' % (pts[-1][1], len(heard)), 11,
                  INK, 'end'))
    o.append(text(x0, yc + hc + 40, 'n on the horizontal axis', 11, MUTED))
    H = yc + hc + 60
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (Wd, H, Wd, H),
           '<rect width="100%" height="100%" fill="{}"/>'.format(PAPER)] + o + ['</svg>']
    open(os.path.join(HERE, 'doors.svg'), 'w').write('\n'.join(svg))


if __name__ == '__main__':
    d = centre_wheels()
    print('centre-wheels.svg: doors among +3..+90 within 200 ticks:', sorted(d.items()))
    if os.path.exists(os.path.join(HERE, 'doors-results.json')):
        doors_svg()
        print('doors.svg written')

#!/usr/bin/env python3
"""claudeCloud_east_picture.py: one picture for the east-side note (ledger K120; METHOD section 7).

MEANT TO SHOW.  Beside a centre that alternates, the east half is a small engine at sites 1 to 5 that kicks the centre.
Take one east and flip a single cell far out at site +24.  In the trap (left panel) the difference creeps west, enters
the engine and changes the kicks: the far cell is heard.  In the ether lock (right panel) the same flip is stopped at
site 15 for ever, and the kicks never change.

WHAT WOULD SURPRISE.  A difference that stops in the left panel, or one that passes site 15 in the right panel.

COMMAND:  python3 claudeCloud_east_picture.py [OUT.svg]
The easts are drawn from Python's own generator with the seed below; the first east of each kind is used.
"""
import pathlib
import random
import sys

HERE = pathlib.Path(__file__).resolve().parent
SEED, S0, L, W, MAXROWS = 2026120304, 300, 24, 52, 150       # S0 white ticks before the flip; flip at site L; W sites drawn
CELL = 5
BLACK, WHITE, DIFF, CENTRE_B, CENTRE_W, INK, MUTED, BG, WALL = '#2a2a2e', '#ffffff', '#e0760a', '#8d939c', '#e4e6ea', '#1b1b1f', '#5c5f66', '#fbfbf9', '#1f6fb5'


def step(y, c, mask):
    """One tick of the east half y (bit i is site i+1) beside a centre of colour c."""
    return (((y << 1) | c) ^ (y | (y >> 1))) & mask


def kicks(y, n, mask):
    """Run n white ticks from a white-centre tick; return the kick bits and the final state."""
    out = []
    for _ in range(n):
        out.append(y & 1)
        y = step(y, 0, mask)
        y = step(y, 1, mask)
    return out, y


def kind(k):
    """Trap: every gap between kicks in the last 100 white ticks is 3 or 5.  Ether lock: the last 90 kick bits alternate."""
    tail = k[-90:]
    if any(tail) and all(tail[i] != tail[i + 1] for i in range(len(tail) - 1)):
        return 'E'
    pos = [i for i, v in enumerate(k[-100:]) if v]
    if len(pos) > 4 and all(b - a in (3, 5) for a, b in zip(pos, pos[1:])):
        return 'T'
    return 'O'


def run_pair(y, rows, mask):
    """From a white-centre tick: the two runs (flip at site L in the second), row by row."""
    a, b, c, out = y, y ^ (1 << (L - 1)), 0, []
    for _ in range(rows):
        out.append((c, a, b))
        a, b, c = step(a, c, mask), step(b, c, mask), c ^ 1
    return out


def choose():
    rng = random.Random(SEED)
    n = 2 * (2 * S0 + MAXROWS) + W + 64
    mask = (1 << n) - 1
    found = {}
    while len(found) < 2:
        y0 = rng.getrandbits(n)
        k, y = kicks(y0, S0, mask)
        cls = kind(k)
        if cls in found or cls == 'O':
            continue
        rows = run_pair(y, MAXROWS, mask)
        heard = next((t for t, (c, a, b) in enumerate(rows) if c == 0 and (a ^ b) & 1), None)
        if cls == 'T' and (heard is None or not 70 <= heard <= 110):
            continue                                   # a typical hearing time, so the picture is not a special case
        found[cls] = (rows, heard)
    return found


def runs_path(cells, x0, y0):
    """One SVG path for a list of (row, first site, last site) runs."""
    return ''.join('M%d %dh%dv%dh-%dz' % (x0 + (s - 1) * CELL, y0 + r * CELL, (e - s + 1) * CELL, CELL, (e - s + 1) * CELL) for r, s, e in cells)


def panel(parts, rows, heard, x, y, title, lines):
    nrows = len(rows)
    gx, kx, cx, sx = x, x + 34, x + 62, x + 62 + CELL + 3          # gap numbers, kick marks, centre column, site 1
    parts.append('<text x="%d" y="%d" class="h">%s</text>' % (x, y - 44, title))
    for i, ln in enumerate(lines):
        parts.append('<text x="%d" y="%d" class="m">%s</text>' % (x, y - 28 + 14 * i, ln))
    y += 14 * len(lines) - 6
    parts.append('<text x="%d" y="%d" class="t" text-anchor="middle">kicks</text>' % (kx + 8, y - 6))
    parts.append('<text x="%d" y="%d" class="t" text-anchor="end">gaps</text>' % (gx + 26, y - 6))
    for s in (1, 5, 10, 15, 20, 30, 35, 40, 45, 50):
        parts.append('<text x="%.1f" y="%d" class="t" text-anchor="middle">%s%d</text>' % (sx + (s - 0.5) * CELL, y - 6, '+' if s == 1 else '', s))
    parts.append('<text x="%.1f" y="%d" class="g" style="fill:%s" text-anchor="middle">flip</text>' % (sx + (L - 0.5) * CELL, y - 6, DIFF))
    parts.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s" stroke="#c9ccd1" stroke-width="0.5"/>' % (sx, y, W * CELL, nrows * CELL, WHITE))
    black, diff, cb, cw = [], [], [], []
    for r, (c, a, b) in enumerate(rows):
        (cb if c else cw).append((r, 1, 1))
        d = a ^ b
        for colour, bits in ((black, a & ~d), (diff, d)):
            s = 1
            while s <= W:
                if (bits >> (s - 1)) & 1:
                    e = s
                    while e + 1 <= W and (bits >> e) & 1:
                        e += 1
                    colour.append((r, s, e)); s = e + 1
                else:
                    s += 1
    parts.append('<path d="%s" fill="%s"/>' % (runs_path(cw, cx, y), CENTRE_W))
    parts.append('<path d="%s" fill="%s"/>' % (runs_path(cb, cx, y), CENTRE_B))
    parts.append('<path d="%s" fill="%s"/>' % (runs_path(black, sx, y), BLACK))
    parts.append('<path d="%s" fill="%s"/>' % (runs_path(diff, sx, y), DIFF))
    for r in range(0, nrows, 20):
        parts.append('<text x="%d" y="%d" class="t" text-anchor="start">tick %d</text>' % (sx + W * CELL + 4, y + r * CELL + 5, r))
    # kick marks and gaps: the unflipped run in ink, the flipped run in orange once the two differ
    for which, colour, dx in ((1, INK, 0), (2, DIFF, 9)):
        last = None
        for r, row in enumerate(rows):
            if row[0] == 0 and row[which] & 1:
                parts.append('<rect x="%d" y="%.1f" width="7" height="%d" fill="%s"/>' % (kx + dx, y + r * CELL, CELL, colour))
                if last is not None and (which == 1 or (heard is not None and r >= heard)):
                    parts.append('<text x="%d" y="%.1f" class="g" style="fill:%s" text-anchor="end">%d</text>'
                                 % (gx + (12 if which == 1 else 26), y + (last + r) / 2 * CELL + 5.5, colour, (r - last) // 2))
                last = r
    return y, sx, kx


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'east-hearing.svg'
    found = choose()
    (rt, ht), (re_, he) = found['T'], found['E']
    assert ht is not None and he is None
    rt = rt[:min(MAXROWS, ht + 36)]
    least = min((d & -d).bit_length() for c, a, b in re_ for d in [a ^ b] if d)   # the westernmost site the difference reaches
    top, pw = 190, 62 + CELL + 3 + W * CELL + 46
    width, height = 40 + 2 * pw + 40, top + 3 * 14 + MAXROWS * CELL + 34
    p = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" role="img" aria-label="One far cell of the east flipped beside an alternating centre: heard in the trap, stopped at site %d in the ether lock">' % (width, height, width, height, least),
         '<style>text{font-family:Helvetica,Arial,sans-serif;fill:%s}.title{font-size:16px;font-weight:600}.h{font-size:13px;font-weight:600}.m{font-size:12px;fill:%s}.t{font-size:9px;fill:%s}.g{font-size:10px;font-weight:600}</style>' % (INK, MUTED, MUTED),
         '<rect width="100%%" height="100%%" fill="%s"/>' % BG,
         '<text x="40" y="26" class="title">One far cell flipped in the east: heard at the centre in the trap, stopped in a lock</text>',
         '<text x="40" y="46" class="m">Each row is one tick; time runs down. The grey column is the centre (dark = black). To its right are sites +1, +2, … of the east half.</text>',
         '<text x="40" y="61" class="m">The centre is made to alternate for ever. Two runs are drawn on top of each other: one east, and the same east with the single</text>',
         '<text x="40" y="76" class="m">cell at site +%d flipped in the top row. A kick is a black cell at +1 on a white-centre tick, marked at the left: dark for the first</text>' % L,
         '<text x="40" y="91" class="m">run, orange for the flipped run. The numbers are the gaps between kicks, in white ticks (orange: the flipped run, once it differs).</text>']
    x = 40
    for colour, label in ((BLACK, 'black in both runs'), (DIFF, 'the two runs differ here'), (CENTRE_B, 'centre black'), (CENTRE_W, 'centre white')):
        p.append('<rect x="%d" y="101" width="12" height="12" fill="%s" stroke="#9aa0a6" stroke-width="0.5"/><text x="%d" y="111" class="m">%s</text>' % (x, colour, x + 18, label))
        x += 34 + 7 * len(label)
    y1, sx1, kx1 = panel(p, rt, ht, 40, top, 'In the trap: the flip is heard',
                    ['The difference creeps west, about one site in four ticks,', 'and reaches site +1 at tick %d. From there the kicks of the' % ht, 'flipped run (orange marks) are no longer those of the first.'])
    p.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="%s" stroke-width="1"/>' % (kx1 - 26, y1 + ht * CELL + CELL / 2, sx1 - 2, y1 + ht * CELL + CELL / 2, DIFF))
    y2, sx2, kx2 = panel(p, re_, he, 40 + pw + 40, top, 'In the ether lock: the flip is stopped',
                    ['The same flip, in an east that kicks at every second white tick.', 'The difference spreads east for ever but never comes west of', 'site +%d. The kicks of the two runs stay the same (gap 2).' % least])
    xw = sx2 + (least - 1) * CELL - 0.5
    p.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s" stroke-width="1.5"/>' % (xw, y2 - 3, xw, y2 + len(re_) * CELL + 6, WALL))
    p.append('<text x="%.1f" y="%d" class="g" style="fill:%s" text-anchor="middle">nothing differs west of site +%d</text>' % (xw + 30, y2 + len(re_) * CELL + 18, WALL, least))
    p.append('</svg>')
    out.write_text('\n'.join(p) + '\n')
    print('trap: first heard at tick %d after the flip; ether lock: the difference never comes west of site %d in %d ticks' % (ht, least, len(re_)))


if __name__ == '__main__':
    main()

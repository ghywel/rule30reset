#!/usr/bin/env python3
"""Pictures for the toy-model hunt (K130).

Usage: claudeCloud_toy_pictures.py RESULTS_DIR OUT_DIR

Writes four pictures into OUT_DIR:
  toy-six-patterns.svg   six patterns grown from one cell, with their centre columns: five settled, one open
  toy-census.svg         what the centre column does in every rule of the census, family by family
  toy-reach.svg          how far the wall argument and the echo argument reach, against what they need
  toy-mimic.svg          a rule of Rule 30's kind that hides Rule 90: its pattern and where its disorder goes
The patterns are computed here.  The chart numbers are read from RESULTS_DIR: summary.json, verify.json,
extra.json and mimic.json, as written by claudeCloud_toy_summary.py, claudeCloud_toy_verify.py,
claudeCloud_toy_extra.py and claudeCloud_toy_mimic.py.
"""
import base64
import io
import json
import math
import os
import sys

import numpy as np
from PIL import Image

INK = "#0b0b0b"
SEC = "#52514e"
MUTED = "#8a8983"
SURF = "#fcfcfb"
GRID = "#e4e3df"
BLUE = "#2a78d6"
ORANGE = "#eb6834"
AQUA = "#1baf7a"
YELLOW = "#eda100"
WALLGREY = "#dcdbd5"
TINT = "#fdeeb5"
GOOD = "#0ca30c"
CRIT = "#d03b3b"
FONT = "font-family=\"Helvetica, Arial, sans-serif\""


def rgb(h):
    return tuple(int(h[i:i + 2], 16) for i in (1, 3, 5))


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def text(x, y, s, size=15, fill=INK, weight="normal", anchor="start", extra=""):
    return (f'<text x="{x:.1f}" y="{y:.1f}" {FONT} font-size="{size}" fill="{fill}" font-weight="{weight}" '
            f'text-anchor="{anchor}" {extra}>{esc(s)}</text>')


def png_uri(arr, palette, sx, sy):
    """arr: 2-D array of palette indices -> data URI of a PNG scaled by (sx, sy) with hard pixels."""
    lut = np.array([rgb(c) for c in palette], dtype=np.uint8)
    img = Image.fromarray(lut[arr], "RGB").resize((arr.shape[1] * sx, arr.shape[0] * sy), Image.NEAREST)
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode()


# ---------------------------------------------------------------------------------------------------- patterns

def grow(T, step):
    W = T + 6
    x = np.zeros(2 * W + 1, dtype=np.uint8)
    x[W] = 1
    rows = [x]
    for _ in range(T - 1):
        x = step(x, W)
        rows.append(x)
    return np.array(rows), W


def table_step(F):
    def step(x, W):
        n = np.zeros_like(x)
        n[1:-1] = F[x[:-2], x[1:-1], x[2:]]
        return n
    return step


def table(K, f):
    F = np.zeros((K, K, K), dtype=np.uint8)
    for l in range(K):
        for c in range(K):
            for r in range(K):
                F[l, c, r] = f(l, c, r)
    return F


RULE30 = table(2, lambda l, c, r: l ^ (c | r))
RULE90 = table(2, lambda l, c, r: l ^ r)
LIN3 = table(3, lambda l, c, r: (l + r) % 3)
QUAD3 = table(3, lambda l, c, r: (l + r + c * c) % 3)


def walled_step(d):
    base = table_step(RULE30)

    def step(x, W):
        n = base(x, W)
        n[W + d + 1:] = 0
        return n
    return step


def echo_step(x, W):
    """Rule 30 on sites <= 0; new(i) = old(i-1) XOR old(i+3) on sites >= 1."""
    n = np.zeros_like(x)
    n[1:W + 1] = x[0:W] ^ (x[1:W + 1] | x[2:W + 2])
    L = len(x)
    n[W + 1:L - 3] = x[W:L - 4] ^ x[W + 4:L]
    return n


def panel(rows, W, T, east_colour=None, wall=None):
    """Palette indices: 0 surface, 1 ink, 2 blue, 3 orange, 4 wall grey, 5 centre tint."""
    a = rows[:, W - T:W + T + 1].astype(np.uint8).copy()
    c = T
    if east_colour is not None:
        east = a[:, c + 1:]
        east[east == 1] = east_colour
    if wall is not None:
        a[:, c + wall + 1:] = 4
    col = a[:, c]
    col[col == 0] = 5
    return a


def bar(rows, W):
    col = rows[:, W].astype(np.uint8).copy()
    col[col == 0] = 0
    return col.reshape(1, -1)


def six_patterns(out):
    T = 96
    pal = [SURF, INK, BLUE, ORANGE, WALLGREY, TINT]
    specs = [
        ("Rule 90 · two colours · mirror-symmetric",
         "The two wings cancel at the centre: its column goes blank.",
         "repeats", "Centre column repeats (all white). No use as a model.",
         grow(T, table_step(RULE90)), {}),
        ("new = left + right (mod 3) · three colours · linear",
         "The wings add instead of cancelling. Thin centre column.",
         "proved", "Proved never to repeat (classical; also by the mirror argument).",
         grow(T, table_step(LIN3)), {}),
        ("new = left + right + centre² (mod 3) · not linear",
         "Looks like noise, yet the centre column fixes the whole pattern.",
         "proved", "Proved never to repeat (mirror argument, this block).",
         grow(T, table_step(QUAD3)), {}),
        ("Rule 30 with a white wall 12 cells east (grey)",
         "The east is a 12-cell strip: it can only be in 4,096 states.",
         "proved", "Proved never to repeat (Jen's argument; the kit has distance 0).",
         grow(T, walled_step(12)), {"wall": 12}),
        ("Rule 30 on the west, a linear east (orange)",
         "The east hands the centre its own past back after 1, 5, 21, 85, … ticks.",
         "proved", "Proved never to repeat (echo argument, this block).",
         grow(T, echo_step), {"east_colour": 3}),
        ("Rule 30",
         "The east is as disorderly as the west and never settles.",
         "open", "Open: this is Problem 1.",
         grow(T, table_step(RULE30)), {}),
    ]
    S = 3
    pw, ph = (2 * T + 1) * S, T * S
    gap, left, top = 42, 40, 150
    rowh = ph + 196
    width = left * 2 + 3 * pw + 2 * gap
    height = top + rowh + ph + 118 + 62
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="{width}" '
         f'height="{height}" viewBox="0 0 {width} {height}">',
         f'<rect width="{width}" height="{height}" fill="{SURF}"/>',
         text(left, 44, "Six patterns grown from one cell. Five centre columns are settled; Rule 30's is the prize "
              "question.", 25, INK, "bold"),
         text(left, 74, "Time runs down. The centre column is tinted yellow, and the strip under each pattern shows "
              "it again, left to right, for the first 96 ticks.", 16, SEC),
         text(left, 98, "What this is meant to show: in every relative we can prove, the east side is tame. In Rule 30 "
              "it is not.", 16, SEC)]
    rowlabels = ["Mirror-symmetric rules: the east is the west in a mirror",
                 "Rule 30 on the west, with three different easts"]
    for k, (title, line, status, verdict, (rows, W), opt) in enumerate(specs):
        r, c = divmod(k, 3)
        x0 = left + c * (pw + gap)
        y0 = top + r * rowh
        if c == 0:
            o.append(text(left, y0 - 14, rowlabels[r], 18, INK, "bold"))
            o.append(f'<line x1="{left}" y1="{y0 - 6}" x2="{width - left}" y2="{y0 - 6}" stroke="{GRID}" '
                     f'stroke-width="1"/>')
        o.append(text(x0, y0 + 22, title, 16, INK, "bold"))
        o.append(text(x0, y0 + 43, line, 14.5, SEC))
        iy = y0 + 56
        a = panel(rows, W, T, **opt)
        o.append(f'<image x="{x0}" y="{iy}" width="{pw}" height="{ph}" xlink:href="{png_uri(a, pal, S, S)}" '
                 f'style="image-rendering:pixelated"/>')
        cx = x0 + T * S + S / 2
        o.append(f'<path d="M{cx - 6:.1f} {iy - 9} L{cx + 6:.1f} {iy - 9} L{cx:.1f} {iy - 1} Z" fill="{SEC}"/>')
        if "wall" in opt:
            wx = x0 + (T + opt["wall"] + 1) * S
            o.append(f'<line x1="{wx}" y1="{iy}" x2="{wx}" y2="{iy + ph}" stroke="{SEC}" stroke-width="1.5"/>')
            o.append(text(wx + 8, iy + 18, "wall", 13, SEC))
        by = iy + ph + 22
        o.append(text(x0, by - 5, "centre column, ticks 0 to 95", 12.5, MUTED))
        b = bar(rows, W)
        o.append(f'<image x="{x0}" y="{by}" width="{T * 6}" height="16" xlink:href="{png_uri(b, pal, 6, 16)}" '
                 f'style="image-rendering:pixelated"/>')
        o.append(f'<rect x="{x0}" y="{by}" width="{T * 6}" height="16" fill="none" stroke="{MUTED}" '
                 f'stroke-width="0.8"/>')
        vy = by + 40
        mx, my = x0 + 8, vy - 5
        if status == "proved":
            o.append(f'<circle cx="{mx}" cy="{my}" r="8" fill="{GOOD}"/>')
            o.append(f'<path d="M{mx - 4} {my} L{mx - 1} {my + 3.4} L{mx + 4.4} {my - 3.4}" fill="none" '
                     f'stroke="{SURF}" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>')
        elif status == "open":
            o.append(f'<circle cx="{mx}" cy="{my}" r="7" fill="none" stroke="{CRIT}" stroke-width="2"/>')
            o.append(text(mx, my + 4.2, "?", 12, CRIT, "bold", "middle"))
        else:
            o.append(f'<circle cx="{mx}" cy="{my}" r="7" fill="none" stroke="{MUTED}" stroke-width="2"/>')
            o.append(f'<line x1="{mx - 3.5}" y1="{my}" x2="{mx + 3.5}" y2="{my}" stroke="{MUTED}" stroke-width="2"/>')
        o.append(text(x0 + 24, vy, verdict, 14.5, INK, "bold"))
    o.append(text(left, height - 14, "Colours: black and blue are the cell colours 1 and 2; orange cells belong to the "
                  "linear east; grey is the wall. Generator: claudeCloud_toy_pictures.py.", 12.5, MUTED))
    o.append("</svg>")
    open(os.path.join(out, "toy-six-patterns.svg"), "w").write("\n".join(o) + "\n")


# ------------------------------------------------------------------------------------------------------ census

def census_counts(summ):
    fams = []
    names = {
        "E8": ("Two colours, three inputs", "8 rules; Rule 30 is one of them"),
        "X4": ("Two colours, four inputs", "128 rules"),
        "X5": ("Two colours, five inputs", "32,768 rules"),
        "L3": ("Three colours, left + g(centre, right)", "6,561 rules"),
        "P3": ("Three colours, any rule one-to-one in its left input", "3,359,232 rules"),
        "S3": ("Three colours, mirror family", "72 rules"),
        "Q5": ("Five colours, mirror family (staggered)", "144 rules"),
    }
    for fam in ("E8", "X4", "X5", "L3", "P3", "S3", "Q5"):
        if fam == "P3":
            t1 = summ["P3"]["stage1_totals"]
            t2 = summ["P3"]["stage2_totals"]
            per = t1.get("periodic", 0) + t2.get("periodic", 0)
            rich = t1.get("rich", 0) + t2.get("rich", 0)
            thin = t1.get("sparse", 0) + t2.get("sparse", 0) + t2.get("slaved-sparse", 0)
            both = t2.get("slaved-rich", 0)
            total = summ["P3"]["rules"]
        else:
            t = summ[fam]["totals"]
            per = t.get("periodic", 0)
            rich = t.get("rich", 0)
            thin = t.get("sparse", 0) + t.get("slaved-sparse", 0)
            both = t.get("slaved-rich", 0)
            total = summ[fam]["rules"]
        assert per + rich + thin + both == total, (fam, per, rich, thin, both, total)
        fams.append((names[fam][0], names[fam][1], [per, thin, rich, both], total))
    return fams


def census(summ, mim, out):
    fams = census_counts(summ)
    hidden = mim["M2_rule90_on_pairs"]["rules_with_127_words"]["centre_fits_the_pair_phase_from_tick_400_to_1599"]
    cols = [BLUE, ORANGE, AQUA, YELLOW]
    labels = ["repeats", "never repeats here, but thin or nested", "busy; the west needs more than the centre column",
              "busy, and the centre column alone fixes the west"]
    width, left, bx, bw = 1280, 36, 400, 560
    top, rh = 178, 62
    height = top + rh * len(fams) + 88
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">',
         f'<rect width="{width}" height="{height}" fill="{SURF}"/>',
         text(left, 42, "A busy centre column that fixes its own west is rare, and comes in two kinds", 24, INK,
              "bold"),
         text(left, 70, "Every rule that is one-to-one in its left input, started from one cell. Each bar is one family "
              "of rules, split by what the centre column does.", 15.5, SEC),
         text(left, 92, "What this is meant to show: by the registered test only mirror rules have a busy centre column "
              "that settles what its west needs. A second kind hid in the orange class.", 15.5, SEC)]
    lx = left
    for cfill, lab in zip(cols, labels):
        o.append(f'<rect x="{lx}" y="{114}" width="14" height="14" rx="3" fill="{cfill}"/>')
        o.append(text(lx + 20, 126, lab, 13.5, INK))
        lx += 44 + int(6.45 * len(lab))
    o.append(text(bx + bw + 28, top - 16, "busy and fixed", 13.5, INK, "bold"))
    o.append(text(bx + bw + 28, top - 1, "by the centre", 13.5, INK, "bold"))
    for k, (name, sub, counts, total) in enumerate(fams):
        y = top + k * rh + 14
        o.append(text(left, y + 14, name, 15, INK, "bold"))
        o.append(text(left, y + 32, sub, 13, SEC))
        x = bx
        for cfill, lab, n in zip(cols, labels, counts):
            w = bw * n / total
            if n == 0:
                continue
            ww = max(w - 2, 0.8)
            o.append(f'<rect x="{x:.1f}" y="{y}" width="{ww:.1f}" height="28" rx="3" fill="{cfill}">'
                     f'<title>{esc(name)}: {n:,} of {total:,} rules: {esc(lab)}</title></rect>')
            if ww > 62:
                o.append(text(x + ww / 2, y + 19, f"{n:,}", 13, INK, "normal", "middle"))
            x += w
        both = counts[3]
        note = "" if both == 0 else ("  all mirror rules" if k < 5 else "")
        o.append(text(bx + bw + 28, y + 20, f"{both:,}", 19, INK, "bold"))
        if note:
            o.append(text(bx + bw + 28 + 13 * len(f"{both:,}") + 6, y + 20, note.strip(), 13.5, SEC))
        if name.startswith("Three colours, any rule"):
            o.append(text(bx + bw + 28, y + 38, f"+ {hidden:,} that hide Rule 90 (follow-up; in orange)", 13.5, SEC))
    fy = top + rh * len(fams) + 30
    o.append(text(left, fy, "Busy: at least half of all possible short words occur in the second half of the run. "
                  "Fixed by the centre: what the west needs from the centre's east is a function of a short", 13, MUTED))
    o.append(text(left, fy + 17, "stretch of the centre column itself (see predictions.txt for the exact tests). Runs of "
                  "2,048 to 8,192 ticks. Numbers: results/summary.json. Generator: claudeCloud_toy_pictures.py.", 13,
                  MUTED))
    o.append(text(left, fy + 34, "The registered test of busy misses a column that is busy inside a smaller alphabet. "
                  f"A follow-up look (results/mimic.json, toy-mimic.svg) found {hidden:,} such rules in the orange class.",
                  13, MUTED))
    o.append("</svg>")
    open(os.path.join(out, "toy-census.svg"), "w").write("\n".join(o) + "\n")


# ------------------------------------------------------------------------------------------------------- reach

def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def reach(verify, extra, out):
    width, height = 1280, 770
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">',
         f'<rect width="{width}" height="{height}" fill="{SURF}"/>',
         text(36, 42, "How far the two arguments reach, and what they would need for Rule 30", 24, INK, "bold"),
         text(36, 70, "What this is meant to show: both arguments work only while the east stays quiet for longer than "
              "the time already elapsed. Rule 30's east never does.", 15.5, SEC)]

    # ---- left chart: wall
    x0, y0, w, h = 86, 150, 500, 390
    xmin, xmax, ymin, ymax = 1.0, 1024.0, 1.0, 100000.0

    def X(d):
        return x0 + w * (math.log(d) - math.log(xmin)) / (math.log(xmax) - math.log(xmin))

    def Y(v):
        return y0 + h - h * (math.log(v) - math.log(ymin)) / (math.log(ymax) - math.log(ymin))

    o.append(text(36, 118, "A wall d cells east of the centre", 17, INK, "bold"))
    for v, lab in ((1, "1"), (10, "10"), (100, "100"), (1000, "1,000"), (10000, "10,000"), (100000, "100,000")):
        o.append(f'<line x1="{x0}" y1="{Y(v):.1f}" x2="{x0 + w}" y2="{Y(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
        o.append(text(x0 - 8, Y(v) + 4.5, lab, 12.5, SEC, "normal", "end"))
    for d in (1, 4, 16, 64, 256, 1024):
        o.append(f'<line x1="{X(d):.1f}" y1="{y0 + h}" x2="{X(d):.1f}" y2="{y0 + h + 5}" stroke="{MUTED}" '
                 f'stroke-width="1"/>')
        o.append(text(X(d), y0 + h + 21, f"{d:,}", 12.5, SEC, "normal", "middle"))
    o.append(f'<line x1="{x0}" y1="{y0 + h}" x2="{x0 + w}" y2="{y0 + h}" stroke="{MUTED}" stroke-width="1"/>')
    o.append(text(x0 + w / 2, y0 + h + 44, "distance of the wall, d (cells)", 13.5, SEC, "normal", "middle"))
    o.append(text(x0 - 62, y0 - 12, "ticks", 13.5, SEC))
    # the argument's guarantee for period 1 from tick 0: a break by tick 2 * 2^d (in general 2T + 2p * 2^d)
    pts = []
    d = 1.0
    while 2 * 2 ** d <= ymax * 1.0001:
        pts.append((X(d), Y(2 * 2 ** d)))
        d += 0.25
    dtop = math.log2(ymax / 2)
    pts.append((X(dtop), Y(ymax)))
    o.append('<polyline fill="none" stroke="%s" stroke-width="2" points="%s"/>' %
             (ORANGE, " ".join(f"{a:.1f},{b:.1f}" for a, b in pts)))
    # measured
    meas = [(int(k), v["first_difference_from_free"]) for k, v in extra["E5_fixed_wall_centres"].items()
            if int(k) in (1, 2, 4)]
    meas += [(int(k), v["first_difference"]) for k, v in verify["D_wall_return"].items()]
    meas.sort()
    o.append('<polyline fill="none" stroke="%s" stroke-width="2" points="%s"/>' %
             (BLUE, " ".join(f"{X(a):.1f},{Y(b):.1f}" for a, b in meas)))
    for a, b in meas:
        o.append(f'<circle cx="{X(a):.1f}" cy="{Y(b):.1f}" r="5" fill="{BLUE}" stroke="{SURF}" stroke-width="2">'
                 f'<title>wall at distance {a}: the centre first differs from free Rule 30 at tick {b:,}</title>'
                 f'</circle>')
    lgx, lgy = x0 + 196, y0 + h - 92
    o.append(f'<rect x="{lgx}" y="{lgy}" width="12" height="12" rx="3" fill="{ORANGE}"/>')
    o.append(text(lgx + 18, lgy + 11, "what the wall argument can need: the wall", 13, INK))
    o.append(text(lgx + 18, lgy + 27, "standing for 2 × 2^d ticks, even for period 1", 13, INK))
    o.append(f'<rect x="{lgx}" y="{lgy + 40}" width="12" height="12" rx="3" fill="{BLUE}"/>')
    o.append(text(lgx + 18, lgy + 51, "what a wall gives: ticks before the", 13, INK))
    o.append(text(lgx + 18, lgy + 67, "centre first feels it (measured)", 13, INK))
    o.append(text(X(700), Y(1500), "about 5 d", 13, SEC))
    o.append(text(X(18) + 14, Y(60000) + 4, "leaves the chart near d = 16", 13, SEC))
    o.append(text(x0 - 50, y0 + h + 72, "Past d = 4 the argument can need the wall for longer than the centre stays unaware of it, "
                  "and the", 13.5, SEC))
    o.append(text(x0 - 50, y0 + h + 90, "gap doubles with every cell. So the walled theorem, true for every d, tells us nothing "
                  "about the free pattern.", 13.5, SEC))

    # ---- right chart: echoes
    x1, w1 = 720, 520
    tmin, tmax = 1.0, 10000.0

    def XT(t):
        return x1 + w1 * (math.log(t) - math.log(tmin)) / (math.log(tmax) - math.log(tmin))

    o.append(text(680, 118, "When the east speaks to the centre", 17, INK, "bold"))
    rows = [
        ("Rule 30 west, linear east returning the past after 1, 5, 21, 85, … ticks", "each quiet stretch is three times "
         "the time before it: proved", INK, [(4 ** j - 1) // 3 for j in range(1, 8)], "proved"),
        ("Rule 30 with a wall that steps back at ticks 4, 16, 64, … (distance log₄ t)", "each quiet stretch is three "
         "times the time before it: proved", INK, [4 ** j for j in range(1, 7)], "proved"),
        ("Rule 30 west, Rule 90 east: echoes after 1, 3, 7, 15, … ticks", "each quiet stretch equals the time before "
         "it: a few ticks short. Open", INK, [2 ** j - 1 for j in range(1, 14)], "open"),
        ("Rule 30 west, Rule 150 east: echoes after 1, 2, 5, 6, 7, 8, 9, 10, 13, … ticks", "two delays in three: no "
         "quiet stretch at all, though the east is fully known. Open",
         INK, [k for k in range(1, 10001) if (v2(k) + v2(k + 1)) % 2 == 1], "open"),
    ]
    ry = 168
    for name, note, colr, ts, status in rows:
        o.append(text(680, ry, name, 14, INK, "bold"))
        o.append(text(680, ry + 18, note, 13, SEC))
        ly = ry + 44
        o.append(f'<line x1="{x1}" y1="{ly}" x2="{x1 + w1}" y2="{ly}" stroke="{GRID}" stroke-width="2"/>')
        dense = len(ts) > 100
        if dense:                                    # too many dots to draw one by one: a bar from tick 5 on
            o.append(f'<rect x="{XT(5) - 6:.1f}" y="{ly - 6}" width="{XT(tmax) - XT(5) + 6:.1f}" height="12" rx="6" '
                     f'fill="{colr}"><title>{esc(name)}</title></rect>')
        for t in ts:
            if tmin <= t <= (2 if dense else tmax):
                o.append(f'<circle cx="{XT(t):.1f}" cy="{ly}" r="6" fill="{colr}" stroke="{SURF}" '
                         f'stroke-width="2"><title>{esc(name)}: tick {t:,}</title></circle>')
        ry += 92
    o.append(text(680, ry, "Rule 30 itself", 14, INK, "bold"))
    lw = extra["E4_window_lemma_rule30"]["longest_wait"]
    o.append(text(680, ry + 18, f"something new from the east at almost every tick; longest quiet stretch seen: "
                  f"{lw['wait']} ticks. Open", 13, SEC))
    ly = ry + 44
    o.append(f'<rect x="{x1}" y="{ly - 6}" width="{w1}" height="12" rx="4" fill="{MUTED}"/>')
    ay = ly + 34
    o.append(f'<line x1="{x1}" y1="{ay}" x2="{x1 + w1}" y2="{ay}" stroke="{MUTED}" stroke-width="1"/>')
    for t in (1, 10, 100, 1000, 10000):
        o.append(f'<line x1="{XT(t):.1f}" y1="{ay}" x2="{XT(t):.1f}" y2="{ay + 5}" stroke="{MUTED}" stroke-width="1"/>')
        o.append(text(XT(t), ay + 21, f"{t:,}", 12.5, SEC, "normal", "middle"))
    o.append(text(x1 + w1 / 2, ay + 44, "tick (each dot: the east changes what it tells the centre)", 13.5, SEC,
                  "normal", "middle"))
    o.append(text(36, height - 32, "The orange curve is the wall argument's own guarantee (2T + 2p × 2^d ticks for "
                  "period p from tick T), not a measurement.", 12.5, MUTED))
    o.append(text(36, height - 14, "Numbers: results/verify.json (part D) and results/extra.json (E4, E5). Generator: "
                  "claudeCloud_toy_pictures.py.", 12.5, MUTED))
    o.append("</svg>")
    open(os.path.join(out, "toy-reach.svg"), "w").write("\n".join(o) + "\n")


# ------------------------------------------------------------------------------------------------------- mimic

PERM3 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]


def p3_table(code):
    p = [int(ch) for ch in code]
    return table(3, lambda l, c, r: PERM3[p[3 * c + r]][l])


def pair_front(rows, W, A, B, q):
    """For each row t: the leftmost site >= -t that does not fit the phase of 0s and AB pairs."""
    idx = np.arange(rows.shape[1]) - W
    out = []
    for t in range(rows.shape[0]):
        x = rows[t]
        par = (idx + t) % 2 == q
        ok = (x == 0) | ((x == A) & par & (np.roll(x, -1) == B)) | ((x == B) & ~par & (np.roll(x, 1) == A))
        bad = np.flatnonzero(~ok[W - t:])
        out.append(int(bad[0]) - t if len(bad) else t + 1)
    return out


def mimic(mim, out):
    sc = mim["M3_showcase"]
    code, (A, B) = sc["code"], sc["pair"]
    q = 0 if sc["parity_of_left_members"].endswith("even") else 1
    T, S = 180, 2
    rows, W = grow(T, table_step(p3_table(code)))
    front = pair_front(rows, W, A, B, q)
    pal = [SURF, INK, BLUE, ORANGE, WALLGREY, TINT]
    a = panel(rows, W, T)
    width, height = 1280, 760
    left, top = 36, 150
    pw, ph = (2 * T + 1) * S, T * S
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="{width}" '
         f'height="{height}" viewBox="0 0 {width} {height}">',
         f'<rect width="{width}" height="{height}" fill="{SURF}"/>',
         text(left, 42, "A second way a centre column can fix its own west: the rule hides Rule 90", 24, INK, "bold"),
         text(left, 70, f"Rule {code}: three colours, one-to-one in its left input only, like Rule 30. The census found "
              "it; the registered test filed it as thin.", 15.5, SEC),
         text(left, 92, "What this is meant to show: the centre column runs through an orderly phase that obeys Rule 90. "
              "The disorder keeps to a band along the east edge. While it stays there,", 15.5, SEC),
         text(left, 112, "the centre column fixes its own west and so can never repeat.", 15.5, SEC)]
    # ---- left: the pattern
    o.append(text(left, top - 8, f"The pattern, first {T} ticks (time runs down)", 16, INK, "bold"))
    iy = top + 6
    o.append(f'<image x="{left}" y="{iy}" width="{pw}" height="{ph}" xlink:href="{png_uri(a, pal, S, S)}" '
             f'style="image-rendering:pixelated"/>')
    cx = left + T * S + S / 2
    o.append(f'<path d="M{cx - 6:.1f} {iy - 9} L{cx + 6:.1f} {iy - 9} L{cx:.1f} {iy - 1} Z" fill="{SEC}"/>')
    pts = " ".join(f"{left + (T + front[t]) * S:.1f},{iy + t * S + S / 2:.1f}" for t in range(4, T))
    o.append(f'<polyline fill="none" stroke="{ORANGE}" stroke-width="2" points="{pts}"/>')
    o.append(text(left, iy + 26, "West of the orange line (the front)", 13.5, INK))
    o.append(text(left, iy + 43, "every cell fits the pair phase:", 13.5, INK))
    o.append(text(left, iy + 60, "black-blue pairs that behave", 13.5, INK))
    o.append(text(left, iy + 77, "like the cells of Rule 90.", 13.5, INK))
    o.append(text(left + pw, iy + 26, "East of it: the disordered band,", 13.5, INK, "normal", "end"))
    o.append(text(left + pw, iy + 43, "along the east edge.", 13.5, INK, "normal", "end"))
    by = iy + ph + 30
    o.append(text(left, by - 5, f"centre column, ticks 0 to {T - 1}", 12.5, MUTED))
    b = bar(rows, W)
    o.append(f'<image x="{left}" y="{by}" width="{T * 4}" height="16" xlink:href="{png_uri(b, pal, 4, 16)}" '
             f'style="image-rendering:pixelated"/>')
    o.append(f'<rect x="{left}" y="{by}" width="{T * 4}" height="16" fill="none" stroke="{MUTED}" stroke-width="0.8"/>')
    words = sc["centre"]["words_of_length"]
    conflicts = sc["east_function_conflicts"]
    o.append(text(left, by + 44, f"Its centre column uses {words['10']:,} of the 2,047 ten-cell words the pair phase "
                  "allows: as busy as coin flips inside its alphabet.", 14.5, INK))
    o.append(text(left, by + 66, "Its east neighbour is one fixed function of the centre cell now and one tick later: "
                  f"{conflicts} exceptions from tick 16 to tick {sc['ticks']:,}.", 14.5, INK))
    # ---- right: the front over a long run
    fr = sc["front_sampled_every_20_ticks"]
    n = sc["ticks"]
    x0, y0, w, h = 870, top + 40, 340, 340
    o.append(text(x0 - 46, top - 8, f"Where the front stands, {n:,} ticks", 16, INK, "bold"))

    def X(t):
        return x0 + w * t / n

    def Y(v):
        return y0 + h - h * v / n
    for v in (0, 5000, 10000, 15000, 20000):
        if v > n:
            continue
        o.append(f'<line x1="{x0}" y1="{Y(v):.1f}" x2="{x0 + w}" y2="{Y(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
        o.append(text(x0 - 8, Y(v) + 4.5, f"{v:,}", 12.5, SEC, "normal", "end"))
        o.append(f'<line x1="{X(v):.1f}" y1="{y0 + h}" x2="{X(v):.1f}" y2="{y0 + h + 5}" stroke="{MUTED}" '
                 f'stroke-width="1"/>')
        o.append(text(X(v), y0 + h + 21, f"{v:,}", 12.5, SEC, "normal", "middle"))
    o.append(text(x0 + w / 2, y0 + h + 44, "tick", 13.5, SEC, "normal", "middle"))
    o.append(text(x0 - 46, y0 - 14, "cells east of the centre", 12.5, SEC))
    o.append(f'<line x1="{X(0):.1f}" y1="{Y(0):.1f}" x2="{X(n):.1f}" y2="{Y(n):.1f}" stroke="{MUTED}" '
             f'stroke-width="2"/>')
    pts = " ".join(f"{X(20 * i):.1f},{Y(v):.1f}" for i, v in enumerate(fr))
    o.append(f'<polyline fill="none" stroke="{ORANGE}" stroke-width="2" points="{pts}"/>')
    o.append(f'<line x1="{x0}" y1="{y0 + h}" x2="{x0 + w}" y2="{y0 + h}" stroke="{INK}" stroke-width="1.5"/>')
    o.append(text(X(n * 0.36), Y(n * 0.52), "east edge of the pattern", 13, INK, "normal", "middle",
                  f'transform="rotate(-45 {X(n * 0.36):.1f} {Y(n * 0.52):.1f})"'))
    o.append(text(X(n * 0.62), Y(n * 0.28), "the front", 13, INK, "normal", "middle",
                  f'transform="rotate(-31.5 {X(n * 0.62):.1f} {Y(n * 0.28):.1f})"'))
    o.append(text(X(n * 0.52), Y(0) - 8, "centre column", 13, INK, "normal", "middle"))
    f = sc["front"]
    last = f["at_tick"][str(n - 1)]
    key = [k for k in f if k.startswith("smallest_from_tick")][0]
    o.append(text(x0 - 46, y0 + h + 76, f"After {n:,} ticks the front stands {last:,} cells east of the centre.", 14.5,
                  INK))
    o.append(text(x0 - 46, y0 + h + 98, f"From tick 16 on it was never closer than {f[key]} cells, and never", 14.5, INK))
    o.append(text(x0 - 46, y0 + h + 120, f"fell back more than {f['largest_backward_excursion']} cells. That it never "
                  "returns is observed,", 14.5, INK))
    o.append(text(x0 - 46, y0 + h + 142, "not proved: it is the one missing step.", 14.5, INK))
    hid = mim["M2_rule90_on_pairs"]["rules_with_127_words"]
    o.append(text(left, height - 36, f"{hid['centre_fits_the_pair_phase_from_tick_400_to_1599']} of the 3,359,232 "
                  "three-colour rules behave this way (centre inside the pair phase from tick 400 to 1,599, full word "
                  "count). In every one the band keeps widening.", 13, MUTED))
    o.append(text(left, height - 18, "Colours: black and blue are the cell colours 1 and 2; the orange line is the front. "
                  "Numbers: results/mimic.json. Generator: claudeCloud_toy_pictures.py.", 13, MUTED))
    o.append("</svg>")
    open(os.path.join(out, "toy-mimic.svg"), "w").write("\n".join(o) + "\n")


def main():
    res, out = sys.argv[1], sys.argv[2]
    summ = json.load(open(os.path.join(res, "summary.json")))
    verify = json.load(open(os.path.join(res, "verify.json")))
    extra = json.load(open(os.path.join(res, "extra.json")))
    mim = json.load(open(os.path.join(res, "mimic.json")))
    six_patterns(out)
    census(summ, mim, out)
    reach(verify, extra, out)
    mimic(mim, out)


if __name__ == "__main__":
    main()

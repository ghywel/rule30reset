#!/usr/bin/env python3
"""Picture for the two-column entropy block (K135).

Usage: claudeCloud_pair_pictures.py LEVELS.tsv AGREE_PREFIX PAIRS_PER_RUN OUT.svg [BIG_PREFIX:PAIRS]

Three panels, all drawn from the files named:
  top     how fast agreement is lost between two east halves fed the same column (exact to 26 ticks from
          LEVELS.tsv, measured to 8,192 from AGREE_PREFIX-deaths.tsv), with the exact extra bits of entropy
          above it and a root law continued from the exact numbers below it;
  left    the exact extra bits times the square root of the length, lengths 4 to 27;
  right   the mean depth of the first differing site among pairs that still agree (AGREE_PREFIX-depth.tsv).
The optional last argument names a run with more pairs; its level from tick 1,024 on, less half the growth per
tick of the variance of one run's logarithm (the bias of averaging logarithms), is drawn as a second line.
"""
import math
import sys

INK = "#0b0b0b"; SEC = "#52514e"; MUTED = "#8a8983"; SURF = "#fcfcfb"; GRID = "#e4e3df"
BLUE = "#2a78d6"; ORANGE = "#eb6834"; AQUA = "#1baf7a"
FONT = 'font-family="Helvetica, Arial, sans-serif"'


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def text(x, y, s, size=14, fill=INK, weight="normal", anchor="start"):
    return (f'<text x="{x:.1f}" y="{y:.1f}" {FONT} font-size="{size}" fill="{fill}" font-weight="{weight}" '
            f'text-anchor="{anchor}">{esc(s)}</text>')


def dot(x, y, colour, tip, r=4.5, hollow=False):
    fill = SURF if hollow else colour
    return (f'<g><title>{esc(tip)}</title><circle cx="{x:.1f}" cy="{y:.1f}" r="{r + 2}" fill="{SURF}"/>'
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{colour}" stroke-width="2"/></g>')


def line(pts, colour, width=2):
    d = " ".join(("M" if i == 0 else "L") + f"{x:.1f},{y:.1f}" for i, (x, y) in enumerate(pts))
    return f'<path d="{d}" fill="none" stroke="{colour}" stroke-width="{width}" stroke-linejoin="round" stroke-linecap="round"/>'


def main():
    levels, prefix, P, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    rows = [l.rstrip("\n").split("\t") for l in open(levels)][1:]
    eta = {int(r[0]) + 1: float(r[4]) for r in rows}                       # extra bits at pair length n
    Q = {0: 1}
    for r in rows:
        Q[int(r[0])] = int(r[12])
    S = {0: 1.0}
    for L in range(1, max(Q) + 1):
        S[L] = sum(4 ** (L - j) * Q[j] for j in range(L + 1)) / 8 ** L
    coll = {L: math.log2(S[L - 1] / S[L]) for L in range(1, max(Q) + 1)}  # bits lost at tick L-1
    d = [list(map(int, l.split("\t")[1:])) for l in list(open(prefix + "-deaths.tsv"))[1:]]
    T, R = len(d), len(d[0])

    def window(a, b):
        per = [sum(-math.log2(1 - d[t][r] / P) for t in range(a, b)) / (b - a) for r in range(R)]
        m = sum(per) / R
        return m, (sum((x - m) ** 2 for x in per) / (R - 1) / R) ** 0.5

    edges = [16]
    while edges[-1] < T:
        edges.append(min(T, int(round(edges[-1] * math.sqrt(2)))))
    wins = [(a, b) + window(a, b) for a, b in zip(edges, edges[1:])]
    floor, floor_se = window(1024, T)
    big = None
    if len(sys.argv) > 5:
        bpre, bP = sys.argv[5].rsplit(":", 1)
        bP = int(bP)
        bd = [list(map(int, l.split("\t")[1:])) for l in list(open(bpre + "-deaths.tsv"))[1:]]
        bT, bR = len(bd), len(bd[0])
        per = [sum(-math.log2(1 - bd[t][r] / bP) for t in range(1024, bT)) for r in range(bR)]
        m = sum(per) / bR
        var = sum((x - m) ** 2 for x in per) / (bR - 1)
        big = (bP, bT, (m - var * math.log(2) / 2) / (bT - 1024))
    depth = [l.rstrip("\n").split("\t") for l in open(prefix + "-depth.tsv")][1:]
    depth = [(int(r[0]), float(r[2])) for r in depth if int(r[0]) <= 6144]

    Wd, Ht = 1120, 930
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{Wd}" height="{Ht}" viewBox="0 0 {Wd} {Ht}">',
         f'<rect width="{Wd}" height="{Ht}" fill="{SURF}"/>']

    # ---------- top panel: rates, log-log ----------
    x0, x1, y0, y1 = 90, 1060, 96, 500
    lx = lambda v: x0 + (x1 - x0) * math.log10(v) / math.log10(8192 * 1.25)
    ymin, ymax = 0.004, 0.6
    ly = lambda v: y1 - (y1 - y0) * (math.log10(v) - math.log10(ymin)) / (math.log10(ymax) - math.log10(ymin))
    o.append(text(x0, 34, "Two east halves of Rule 30, fed the same column, lose agreement at a steady rate", 19, INK, "bold"))
    o.append(text(x0, 58, "Bits per tick against ticks so far, both scales logarithmic. A root law would keep falling along the grey line; "
                  "the measured rate levels off instead.", 14, SEC))
    for v in (0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5):
        o.append(f'<line x1="{x0}" y1="{ly(v):.1f}" x2="{x1}" y2="{ly(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
        o.append(text(x0 - 10, ly(v) + 5, ("%g" % v), 13, MUTED, anchor="end"))
    for v in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192):
        o.append(f'<line x1="{lx(v):.1f}" y1="{y1}" x2="{lx(v):.1f}" y2="{y1 + 5}" stroke="{MUTED}" stroke-width="1"/>')
        o.append(text(lx(v), y1 + 22, f"{v:,}", 13, MUTED, anchor="middle"))
    o.append(f'<line x1="{x0}" y1="{y1}" x2="{x1}" y2="{y1}" stroke="{MUTED}" stroke-width="1"/>')
    o.append(text((x0 + x1) / 2, y1 + 44, "ticks", 13, SEC, anchor="middle"))
    o.append(text(x0 - 62, y0 - 12, "bits per tick", 13, SEC))
    # root law continued from the exact collision numbers at 20..26
    c = sum(coll[L] * math.sqrt(L) for L in range(20, 27)) / 7
    o.append(line([(lx(v), ly(c / math.sqrt(v))) for v in (20, 8192)], MUTED, 1.5))
    o.append(text(lx(600), ly(c / math.sqrt(600)) + 38, "a root law continued from the exact numbers", 13, MUTED, anchor="end"))
    # floor
    o.append(f'<line x1="{lx(700):.1f}" y1="{ly(floor):.1f}" x2="{x1}" y2="{ly(floor):.1f}" stroke="{ORANGE}" stroke-width="1" opacity="0.45"/>')
    o.append(text(x1, ly(floor) - 20, f"level from tick 1,024 on: {floor:.4f} bits a tick, as measured", 14, INK, "bold", anchor="end"))
    if big:
        bP, bT, lev = big
        o.append(f'<line x1="{lx(1024):.1f}" y1="{ly(lev):.1f}" x2="{lx(bT):.1f}" y2="{ly(lev):.1f}" stroke="{INK}" stroke-width="1.5" stroke-dasharray="4 3"/>')
        o.append(text(x1, ly(lev) + 22, f"{bP:,} pairs to tick {bT:,}, corrected: {lev:.4f} (dashed)", 13, SEC, anchor="end"))
    # exact Shannon extra bits
    o.append(line([(lx(n - 1), ly(eta[n])) for n in sorted(eta)], BLUE))
    for n in sorted(eta):
        o.append(dot(lx(n - 1), ly(eta[n]), BLUE, f"extra bits of entropy at {n - 1} ticks of memory: {eta[n]:.6f} (exact)", 3.5))
    o.append(text(lx(30), ly(eta[27]) - 14, "extra bits of entropy a tick, exact to 26 ticks of memory", 14, INK))
    o.append(text(lx(30), ly(eta[27]) + 4, f"({eta[27]:.6f} at the end, never rising)", 13, SEC))
    # exact collision
    o.append(line([(lx(L), ly(coll[L])) for L in sorted(coll)], ORANGE))
    for L in sorted(coll):
        o.append(dot(lx(L), ly(coll[L]), ORANGE, f"agreement lost at tick {L}: {coll[L]:.5f} bits (exact)", 3.5))
    # measured
    o.append(line([(lx(math.sqrt(a * b)), ly(m)) for a, b, m, se in wins], ORANGE))
    for a, b, m, se in wins:
        o.append(dot(lx(math.sqrt(a * b)), ly(m), ORANGE, f"ticks {a:,} to {b - 1:,}: {m:.5f} bits a tick lost (s.e. {se:.5f}), measured", 4.5, hollow=True))
    o.append(text(lx(1.08), ly(coll[2]) + 80, "agreement lost a tick:", 14, INK))
    o.append(text(lx(1.08), ly(coll[2]) + 98, "exact to 26 ticks (filled),", 13, SEC))
    o.append(text(lx(1.08), ly(coll[2]) + 115, "measured to 8,192 (open)", 13, SEC))
    # legend
    lgx, lgy = x1 - 395, y0 + 6
    o.append(dot(lgx, lgy, BLUE, "legend", 4))
    o.append(text(lgx + 12, lgy + 5, "extra bits of entropy a tick (exact)", 13, SEC))
    o.append(dot(lgx, lgy + 22, ORANGE, "legend", 4))
    o.append(text(lgx + 12, lgy + 27, "agreement lost a tick (exact)", 13, SEC))
    o.append(dot(lgx, lgy + 44, ORANGE, "legend", 4, hollow=True))
    o.append(text(lgx + 12, lgy + 49, "agreement lost a tick (measured, 16 runs of 16,000 pairs)", 13, SEC))

    # ---------- left panel: eta * sqrt(n) ----------
    x0, x1, y0, y1 = 90, 530, 640, 850
    o.append(text(x0, 590, "The exact extra bits times √n: flat at the old record, then rising", 16, INK, "bold"))
    o.append(text(x0, 611, "Flat would mean a root law, falling to zero. This is the bottom of a curve with a floor.", 13, SEC))
    ns = [n for n in sorted(eta) if n >= 6]
    vmin, vmax = 0.570, 0.620
    px = lambda n: x0 + (x1 - x0) * (n - 5) / (28 - 5)
    py = lambda v: y1 - (y1 - y0) * (v - vmin) / (vmax - vmin)
    for v in (0.57, 0.58, 0.59, 0.60, 0.61, 0.62):
        o.append(f'<line x1="{x0}" y1="{py(v):.1f}" x2="{x1}" y2="{py(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
        o.append(text(x0 - 10, py(v) + 5, "%.2f" % v, 13, MUTED, anchor="end"))
    for n in (6, 9, 12, 15, 18, 21, 24, 27):
        o.append(text(px(n), y1 + 22, str(n), 13, MUTED, anchor="middle"))
    o.append(f'<line x1="{x0}" y1="{y1}" x2="{x1}" y2="{y1}" stroke="{MUTED}" stroke-width="1"/>')
    o.append(text((x0 + x1) / 2, y1 + 44, "length n of the two-column word, ticks", 13, SEC, anchor="middle"))
    o.append(line([(px(n), py(eta[n] * math.sqrt(n))) for n in ns], BLUE))
    for n in ns:
        o.append(dot(px(n), py(eta[n] * math.sqrt(n)), BLUE, f"n = {n}: {eta[n] * math.sqrt(n):.6f}", 4.5, hollow=(n <= 21)))
    o.append(text(px(15.2), py(0.5860), "to 21: the earlier record (open)", 13, SEC))
    o.append(text(px(27), py(eta[27] * math.sqrt(27)) - 14, "22 to 27: new (filled)", 13, INK, anchor="end"))

    # ---------- right panel: depth ----------
    x0, x1, y0, y1 = 650, 1060, 640, 850
    o.append(text(x0, 590, "Pairs that still agree settle into one state", 16, INK, "bold"))
    o.append(text(x0, 611, "Mean depth, in sites, of the first site where the two rows differ.", 13, SEC))
    qx = lambda v: x0 + (x1 - x0) * math.log10(v) / math.log10(8192)
    qy = lambda v: y1 - (y1 - y0) * v / 12.0
    for v in (0, 3, 6, 9, 12):
        o.append(f'<line x1="{x0}" y1="{qy(v):.1f}" x2="{x1}" y2="{qy(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
        o.append(text(x0 - 10, qy(v) + 5, str(v), 13, MUTED, anchor="end"))
    for v in (1, 8, 64, 512, 4096):
        o.append(text(qx(v), y1 + 22, f"{v:,}", 13, MUTED, anchor="middle"))
    o.append(f'<line x1="{x0}" y1="{y1}" x2="{x1}" y2="{y1}" stroke="{MUTED}" stroke-width="1"/>')
    o.append(text((x0 + x1) / 2, y1 + 44, "ticks", 13, SEC, anchor="middle"))
    o.append(line([(qx(t), qy(v)) for t, v in depth], AQUA))
    for t, v in depth:
        o.append(dot(qx(t), qy(v), AQUA, f"tick {t:,}: mean depth {v:.2f} sites", 4))
    late = [v for t, v in depth if t >= 768]
    o.append(text(x1, qy(sum(late) / len(late)) - 16, f"about {sum(late) / len(late):.1f} sites from tick 768 on", 14, INK, "bold", anchor="end"))
    o.append("</svg>")
    open(out, "w").write("\n".join(o) + "\n")
    print("floor %.5f +- %.5f; root constant %.4f; late depth %.2f; big run %s" % (floor, floor_se, c, sum(late) / len(late), big))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Draw representation.png for K143: Rule 30 and the powers of 3 in the right-edge frame, and
Stoneham's dwelling windows against the Rule 30 centre. Expectations registered beforehand in
viz/PREDICTIONS.md ("Stoneham's lens, 16 December 2026"). Run: python3 -B figure.py [out.png]"""
import sys

from PIL import Image, ImageDraw, ImageFont

T = 192          # ticks shown in panels (a) and (b)
S = 2            # pixels per cell in (a) and (b)
SX, SY = 2, 8    # pixels per cell in the wrapped panels (c) and (d)
INK, PAPER, BG = (25, 25, 25), (255, 255, 255), (246, 246, 246)
RED, PINK = (225, 15, 15), (255, 160, 160)
SOFT = (105, 105, 105)  # black cells of the pyramids, lighter so the red diagonal stands out


def G(x):
    return x ^ ((x << 1) | (x << 2))


def font(size):
    try:
        return ImageFont.load_default(size=size)
    except TypeError:
        return ImageFont.load_default()


def rows_rule30(n):
    out, x = [], 1
    for _ in range(n):
        out.append(x)
        x = G(x)
    return out


def rows_three(n):
    return [3 ** t for t in range(n)]


def centre_bits(n):
    mask, x, out = (1 << (n + 2)) - 1, 1, []
    for t in range(n):
        out.append((x >> t) & 1)
        x = G(x) & mask
    return out


def stoneham_bits(n, guard=96):
    acc, k = 0, 1
    while 3 ** k < n + guard:
        acc += (1 << (n + guard - 3 ** k)) // 3 ** k
        k += 1
    acc >>= guard
    s = bin(acc)[2:].rjust(n, "0")
    return [int(c) for c in s]  # s[i] is digit i+1


def draw_pyramid(img, ox, oy, rows, width_cells):
    px = img.load()
    for t, v in enumerate(rows):
        for j in range(v.bit_length()):
            b = (v >> j) & 1
            on_diag = (j == t)
            col = (RED if b else PINK) if on_diag else (SOFT if b else PAPER)
            x0 = ox + (width_cells - 1 - j) * S
            y0 = oy + t * S
            for dx in range(S):
                for dy in range(S):
                    px[x0 + dx, y0 + dy] = col
        if t >= v.bit_length():  # the diagonal has left the row (cannot happen for these maps)
            pass


def draw_wrapped(img, ox, oy, bits, period, nrows):
    px = img.load()
    for r in range(nrows):
        for c in range(period):
            i = r * period + c
            if i >= len(bits):
                continue
            col = INK if bits[i] else PAPER
            for dx in range(SX):
                for dy in range(SY - 2):
                    px[ox + c * SX + dx, oy + r * SY + dy] = col


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else "representation.png"
    r30, r3 = rows_rule30(T), rows_three(T)
    wa = 2 * (T - 1) + 1
    wb = max(v.bit_length() for v in r3)
    wcells = max(wa, wb)
    pyr_w, pyr_h = wcells * S, T * S
    ks = [4, 5, 6]
    wrap_w = 2 * 3 ** (ks[-1] - 1) * SX
    W = 40 + pyr_w + 60 + pyr_w + 40
    block_h = 3 * SY + 26
    H = 70 + pyr_h + 60 + 2 * (40 + len(ks) * block_h) + 30
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    f_title, f_small = font(17), font(13)

    ax, bx, top = 40, 40 + pyr_w + 60, 70
    d.text((ax, 14), "(a) Rule 30 from one black cell, read from its right edge: bit j = distance j from the edge.",
           fill=INK, font=f_title)
    d.text((ax, 36), "Red: the centre column, bit t at tick t (dark red black, pink white). Time runs down, 192 ticks.", fill=RED, font=f_small)
    d.text((bx, 14), "(b) The powers of 3 in binary, least significant bit on the right.", fill=INK, font=f_title)
    d.text((bx, 36), "Red: bit t of 3^t = floor((3/2)^t) mod 2, the same diagonal.", fill=RED, font=f_small)
    d.rectangle([ax - 1, top - 1, ax + pyr_w, top + pyr_h], outline=(200, 200, 200))
    d.rectangle([bx - 1, top - 1, bx + pyr_w, top + pyr_h], outline=(200, 200, 200))
    draw_pyramid(img, ax, top, r30, wcells)
    draw_pyramid(img, bx, top, r3, wcells)

    n = 3 ** (ks[-1] + 1) + 10
    st, cb = stoneham_bits(n), centre_bits(n)
    y = top + pyr_h + 50
    checks = []
    for label, bits, one_based, name in (
            ("(c) Stoneham's alpha_{2,3}: binary digits (3^k, 3^(k+1)] wrapped at the period 2*3^(k-1), "
             "for k = 4, 5, 6.", st, True, "stoneham"),
            ("(d) The Rule 30 centre column: ticks (3^k, 3^(k+1)] wrapped at the same lengths.", cb, False,
             "centre")):
        d.text((ax, y), label, fill=INK, font=f_title)
        y += 30
        for k in ks:
            p = 2 * 3 ** (k - 1)
            lo = 3 ** k + 1
            seg = [bits[i - 1] if one_based else bits[i] for i in range(lo, 3 ** (k + 1) + 1)]
            rows = [tuple(seg[r * p:(r + 1) * p]) for r in range(3)]
            core = [row[:p - 96] if k >= 6 else row[:p - 8] for row in rows]
            same = core[0] == core[1] == core[2]
            distinct = len(set(rows)) == 3
            checks.append((name, k, "rows identical (margin excluded)" if same else "rows differ",
                           "all rows distinct" if distinct else "some rows equal"))
            d.text((ax, y), f"k={k}, period {p}", fill=(90, 90, 90), font=f_small)
            draw_wrapped(img, ax + 120, y, seg, p, 3)
            y += block_h
        y += 10
    d.text((ax, H - 24), "Exact cells. Generator: research/phase2/representation/figure.py (K143).",
           fill=(90, 90, 90), font=f_small)
    img.save(out, optimize=True)
    for c in checks:
        print(*c)
    print("saved", out, img.size)


if __name__ == "__main__":
    main()

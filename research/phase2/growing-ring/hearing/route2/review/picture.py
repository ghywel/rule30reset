"""python3 picture.py > backgrounds.svg: one changed cell on six repeating backgrounds. No packages needed."""
T, W, S = 84, 84, 3                      # ticks, cells to each side, size of a cell
PANELS = [("1000, 8 ticks", "1000", "west for good"), ("11100, 5 ticks", "11100", "west for good"),
          ("11100000, 40 ticks", "11100000", "west for good"), ("1011100000, 15 ticks", "1011100000", "west for good"),
          ("10, the checkerboard", "10", "every column recovers"), ("1000000, 4 ticks", "0111000", "stands still")]


def step(r):
    return [r[i - 1] ^ (r[i] | r[i + 1]) for i in range(1, len(r) - 1)]


def panel(word):
    """Runs of equal cells as lines, in units of one cell."""
    n, far = len(word), W + 2 * T + 4
    base = [int(word[i % n]) for i in range(-far, far + 1)]
    here = base[:]
    c = far
    here[c] ^= 1
    runs = {"g": "", "b": "", "o": ""}      # background black; changed cells, now black; changed cells, now white
    for t in range(T):
        kinds = ""
        for i in range(-W, W + 1):
            a, b = base[c + i], here[c + i]
            kinds += "." if a == b == 0 else "g" if a == b else "b" if b else "o"
        for kind in runs:
            at, i = None, 0
            while (i := kinds.find(kind, i)) >= 0:
                j = i
                while j < len(kinds) and kinds[j] == kind:
                    j += 1
                runs[kind] += ("M%d %d.5" % (i, t) if at is None else "m%d 0" % (i - at)) + "h%d" % (j - i)
                at = i = j
        base, here, c = step(base), step(here), c - 1
    return runs


def main():
    pw, ph, gap, top = (2 * W + 1) * S, T * S, 28, 46
    width, height = 3 * pw + 4 * gap, 2 * (ph + top) + 74
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="Helvetica, Arial, sans-serif">' % (width, height),
           '<rect width="100%" height="100%" fill="#fff"/>']
    for k, (name, word, note) in enumerate(PANELS):
        ox, oy = gap + (k % 3) * (pw + gap), top + (k // 3) * (ph + top)
        out.append('<text x="%d" y="%d" font-size="17" font-weight="bold" fill="#222">%s</text>' % (ox, oy - 12, name))
        out.append('<text x="%d" y="%d" font-size="15" fill="#555" text-anchor="end">%s</text>' % (ox + pw, oy - 12, note))
        runs = panel(word)
        out.append('<g transform="translate(%d %d) scale(%d)" stroke-width="1">' % (ox, oy, S))
        for kind, colour in (("g", "#c9ced6"), ("o", "#f4b183"), ("b", "#1f5fbf")):
            out.append('<path stroke="%s" d="%s"/>' % (colour, runs[kind]))
        out.append("</g>")
        out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="none" stroke="#9aa0a8"/>' % (ox, oy, pw, ph))
    y = height - 24
    for x, colour, label in ((gap, "#c9ced6", "unchanged black cell"), (gap + 250, "#1f5fbf", "changed cell, now black"),
                             (gap + 520, "#f4b183", "changed cell, now white")):
        out.append('<rect x="%d" y="%d" width="14" height="14" fill="%s"/><text x="%d" y="%d" font-size="15" fill="#333">%s</text>'
                   % (x, y - 12, colour, x + 22, y, label))
    out.append('<text x="%d" y="%d" font-size="15" fill="#333" text-anchor="end">one cell changed at the top, %d ticks, time runs down</text></svg>'
               % (width - gap, y, T))
    print("\n".join(out))


main()

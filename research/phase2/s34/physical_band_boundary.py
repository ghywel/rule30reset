"""Compare the 27-column template cover with 26 and test surviving graphs."""

from physical_cert_recurrence import FINAL, SHORT, TEMPLATES, calendars, permit, spin
from survivor_joint_replay import actual_tail, block_tails, components, edges_for, glue, live_rows


def cases26():
    known = calendars()
    base = (0,)*7 + (1,) + (0,)*7
    general = (base+(0,), base+(1,)) + tuple(tuple(map(int, w)) for w in TEMPLATES)
    marked = tuple(tuple(map(int, w)) for w in SHORT+(FINAL,))
    ordinary = [spin(w, p) for w in general for p in (0, 1)]
    events = [(spin(w, p), w.index(2)) for w in marked for p in (0, 1)]
    count = 0
    remaining = []
    for j in range(3, 23):
        for left in known[j]:
            for normalized in known[25-j]:
                for p in (0, 1):
                    right = spin(normalized, p)
                    count += 1
                    whole = left+(2,)+right+(2,)
                    if any(whole[k:k+len(w)] == w for w in ordinary for k in range(28-len(w))):
                        continue
                    if any(j >= m and whole[j-m:j-m+len(w)] == w for w, m in events):
                        continue
                    remaining.append((left, right))
    return count, remaining


def viable(width, middle, nodes, masks):
    edges = edges_for(width, nodes, masks)
    return [live_rows(nodes, [part]) for part in components(edges)
            if actual_tail(nodes, edges, part, width, middle, True)]


def pad(left, right, east_depth):
    middle = len(left)
    width = middle+1+len(right)
    masks = [permit(left, p) | (1 << middle) | (permit(right, p) << (middle+1))
             for p in (0, 1)]
    flip = right[0]
    active = []
    for l in block_tails(left):
        for r in block_tails(spin(right, flip)):
            active.extend(viable(width, middle, glue(l, (r[flip], r[1-flip]), middle), masks))
    sizes = []
    for extra in range(east_depth+1):
        sizes.append(sorted(sum(map(len, pair)) for pair in active))
        if not active or extra == east_depth:
            break
        bit = 1 << (width+extra)
        masks = [m | bit for m in masks]
        active = [part for pair in active
                  for part in viable(width+extra+1, middle,
                      [(p, row | b) for p in (0, 1) for row in pair[p] for b in (0, bit)], masks)]
    return sizes


if __name__ == "__main__":
    count, remaining = cases26()
    print(count, "normalized calendars,", len(remaining), "survive the short templates")
    for left, right in remaining:
        print("".join(map(str, left+(2,)+right)), pad(left, right, 16))

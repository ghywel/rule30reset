"""Check how long an ambiguity can have an equal-mask past before a merger.

Construct predecessors independently of backward.c, by solving for each
left parent from the right. Bit zero is west. Diagonal states are implicit.
"""
from itertools import product


def preimages(b, w):
    words = set()
    for a, r in product(range(2), repeat=2):
        x = a
        for j in range(w-1, 0, -1):
            a, r = ((b >> j) & 1) ^ (a | r), a
            x = 2*x + a
        # Exterior left bit sets output bit 0 freely.
        words.add(x)
    return words


def trim(w):
    pred = [preimages(x, w) for x in range(1 << w)]
    label = [sum((x >> j & 7 == 5) << j for j in range(w-2))
             for x in range(1 << w)]

    def previous(a, b):
        for x in pred[a]:
            for y in pred[b]:
                if label[x] == label[y]:
                    yield (x, y) if x < y else (y, x)

    # Backward closure checks every possible finite delay to a future merger.
    active = set()
    for x in range(1 << w):
        active.update(pair for pair in previous(x, x) if pair[0] != pair[1])
    queue = list(active)
    for a, b in queue:
        for z in previous(a, b):
            if z[0] != z[1] and z not in active:
                queue.append(z)
                active.add(z)
    print("width", w, "unequal", len(active))
    depth = 0
    seen = (1 << w) - 1
    while True:
        changed = 0
        for a, b in active:
            changed |= a ^ b
        if changed != seen:
            print("  history", depth, "forced",
                  ''.join('-' if changed >> j & 1 else '+' for j in range(w)))
            seen = changed
        # Every equal state has an arbitrarily long equal history.
        # Simultaneous deletion is essential for an exact history length.
        smaller = {(a, b) for a, b in active
                   if any(x == y or (x, y) in active for x, y in previous(a, b))}
        if smaller == active:
            print("  stable", depth, "remaining", len(active))
            return
        active = smaller
        depth += 1


if __name__ == '__main__':
    for width in range(11, 19):
        trim(width)

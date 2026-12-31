"""First entry into the lock, going back in time. A row is the checkerboard left of some even cell; its right side is known."""


def cb(i):
    return i & 1


def first_lock(cells, right, tail, limit=400):
    """cells: the row from an even cell to `right`; beyond, tail(i). The past has the same tail from `right` on."""
    fronts = []
    for t in range(limit):
        lo = min(cells)

        def y(i):
            return cb(i) if i < lo else cells[i] if i <= right else tail(i)
        f = lo
        while y(f) == 0 and y(f + 1) == 1:
            f += 2
        fronts.append(f)
        if ''.join(str(y(f + k)) for k in range(10)) in ('1000111100', '1000111010'):
            return t, fronts
        x = {right: tail(right), right + 1: tail(right + 1)}
        for i in range(right - 1, lo - 9, -1):
            x[i] = y(i + 1) ^ (x[i + 1] | x[i + 2])
        cells = {i: x[i] for i in range(lo - 8, right + 1)}
        right = max(right - 1, lo - 8)
        cells = {i: b for i, b in cells.items() if i <= right}


for flips in ([0], [1], [1, 13], [1, 3, 8], [1, 10, 39, 61], [1, 8, 17, 54, 135]):
    row = {i: cb(i) ^ (i in flips) for i in range(max(flips) + 1)}
    print('changed cells', flips, 'first lock', first_lock(row, max(flips), cb)[0])
print('two opposite checkerboards joined at 0: first lock, fronts', first_lock({0: 1}, 0, lambda i: 1 - cb(i)))
print('black at 0 and 1, white beyond: first lock, fronts', first_lock({0: 1, 1: 1}, 1, lambda i: 0))

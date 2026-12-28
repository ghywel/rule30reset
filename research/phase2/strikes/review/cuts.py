"""Evaluate the exact first-failure thresholds, without a full space-time array.

Index position t+x is bit t+x of row t. A pair of equal prefixes at T,T+P
certifies its own recurrence. For the clock cuts, one more bit flips. For
other white walls we check the full white cycle. Python 3, standard library.
"""
from math import isqrt

T = 176968
WALLS = {2: 1, 7: 2, 28: 4, 399: 8, 53207: 16, 58286: 16, 87866: 16}
BLOCK = isqrt(T)


def tick(row):
    return (row << 2) ^ (row | (row << 1))


def first(row, j):
    """First black bit at or after j. None if the row has run out."""
    bits = row >> max(0, j)
    return max(0, j) + (bits & -bits).bit_length() - 1 if bits else None


def prefix(rows, j, p):
    assert (rows[0] ^ rows[p]) & ((1 << (j+1))-1) == 0
    assert all((r >> j) & 1 == 0 for r in rows[:p])
    return (rows[0] ^ rows[p]) >> (j+1) & 1


def run():
    saved = {}
    row = 1
    for t in range(T):
        if t % BLOCK == 0:
            saved[t] = row
        row = tick(row)
    rows = [row]
    for _ in range(max(WALLS.values())):
        rows.append(tick(rows[-1]))
    flips = {j: prefix(rows, j, p) for j, p in WALLS.items()}
    bad = dict(WALLS)
    edge = {}
    centre = {}
    last = {}
    for u in reversed(saved):
        part = [saved[u]]
        for _ in range(min(BLOCK, T-u)-1):
            part.append(tick(part[-1]))
        if u + BLOCK >= T:
            part.append(rows[0])
        for t, r in reversed(list(enumerate(part, u))):
            center_black = (r >> t) & 1
            for j in WALLS:
                if j not in bad:
                    if center_black:
                        last.setdefault(j, t)
                    continue
                z = first(r, j if t == T else t + bad[j])
                if z is None:
                    if center_black:
                        last.setdefault(j, t)
                    del bad[j]
                    continue
                bad[j] = z-t
                edge[j] = t
                if center_black:
                    if z <= t:
                        centre[j] = t
                    elif j not in last:
                        last[j] = t
    # Independently follow the forward walks from both sides of both thresholds.
    # Group them by start row, then follow their actual horizontal runs.
    todo = {}
    for j in WALLS:
        e, c, a = edge[j], centre[j], last[j]
        for t, x, ok in [(e-1,e-1,True),(e,e,False),(a,0,True),(c,0,False)]:
            todo.setdefault(t, []).append((j, x, ok))
    row = 1
    active = []
    for t in range(T):
        active.extend(todo.get(t, []))
        moving = []
        for j,x,ok in active:
            assert (row >> (t+x)) & 1
            while t+x > 0 and (row >> (t+x-1)) & 1:
                x -= 1
            moving.append((j,x,ok))
        active = moving
        row = tick(row)
    assert row == rows[0] and len(active) == len(WALLS)*4
    for j,x,ok in active:
        assert (row >> (T+x)) & 1 and ((T+x < j) == ok)
    print('T',T,'block',BLOCK,'forward checks',len(active))
    print('wall  lag  next_flips  edge_first_east  centre_last_west  centre_first_east')
    for j,p in WALLS.items():
        print(j,p,flips[j],edge[j],last[j],centre[j])


if __name__ == '__main__':
    run()

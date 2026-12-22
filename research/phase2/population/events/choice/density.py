"""All choices of east, using a 7-site eastern strip. Exact integer certificate."""
K = 7
M = 1 << K
# State (current centre colour, set of eastern masks). In a mask bit 0 is E.
states = [(c, (1 << M)-1) for c in (0, 1)]
ids = {s: i for i, s in enumerate(states)}
arcs = []
for c, initial in states:
    # Group masks by C OR E. For each possible reading, take all their successors.
    succ = [0, 0]
    rest = initial
    while rest:
        low = rest & -rest
        rest -= low
        y = low.bit_length()-1
        u = c | (y & 1)
        z = ((y << 1 | c) ^ (y | (y >> 1))) % M
        succ[u] |= 1 << z
        if y < M//2:               # last site white, arbitrary incoming bit
            succ[u] |= 1 << (z ^ (M//2))
    row = []
    for w in (0, 1):
        for u, new in enumerate(succ):
            if new:
                b = w ^ u
                if (b, new) not in ids:
                    ids[b, new] = len(states)
                    states.append((b, new))
                row.append((ids[b, new], 5 if c or b else 1))
    arcs.append(row)

# No division or floating point. Weights 1 and 5 mark empty and active steps.
def step(v):
    return [sum(a * v[j] for j, a in row) for row in arcs]

v = [1]*len(states)
for _ in range(48):
    v = step(v)
u = step(v)
assert min(v) > 0
assert all(1000*b <= 9343*a for a, b in zip(v, u))
assert 9343**24 * 5 < 10000**24
print('strip width', K, 'states', len(states), 'arcs', sum(map(len, arcs)))
print('min v', min(v), 'max v', max(v))
print('1000 A v <= 9343 v and 5 * 9343^24 < 10000^24')

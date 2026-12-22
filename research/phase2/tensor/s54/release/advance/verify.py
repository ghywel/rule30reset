"""Rule 30 driven at the west by periodic 0111. Verify a sharp four-slip excursion.
Run python3 -I verify.py. No third-party dependencies. Site +1 is bit zero.
"""
from collections import deque

if not __debug__:
    raise SystemExit("assertions required")

# 138 occupied-or-available sites, followed by white. A second genuine example has
# a different initial 20-bit prefix yet reaches exactly the same locked state.
ROWS = [0x2100b5e095ef4c126b7bfdba27d0e73be52, 0xb2a568b0a84a16a5fde9471bc84744b0132]
REF = 825650
LOW = (1 << 20) - 1
WIDTH = 27
MASK = (1 << WIDTH) - 1
LOCK = 107551026
L = 138
WORD = '0' * 128 + '1001' + '0' * (L - 131)


def step(x):
    for wall in (0, 1, 1, 1):
        x = (2*x + wall) ^ (x | (x >> 1))
    return x


def successors(x, width):
    # Four ticks can inspect exactly four further sites at most.
    return {step(x | (bits << width)) & ((1 << width) - 1) for bits in range(16)}


def reach(start, width, stop=None):
    queue = deque([start])
    seen = {start}
    while queue:
        p = queue.popleft()
        if p == stop:
            return True
        for q in successors(p, width):
            if q not in seen:
                seen.add(q)
                queue.append(q)
    return seen if stop is None else False


trap = reach(LOCK, WIDTH)
assert len(trap) == 27 and all(p % 2 == 0 for p in trap)
assert all(successors(p, WIDTH) <= trap for p in trap)
print(f"From {LOCK} the 27-bit prefixes close on {len(trap)} white states under all 16 inputs.")
# A is the strongly connected component of REF on the 20-bit graph.
# Forward membership follows from an initial path from REF, then by the genuine
# trajectory and each possible extension into the trap. For reverse membership
# it suffices to return to REF from every projected trap state, since the
# genuine trajectory takes each earlier state into the trap.
projections = {p & LOW for p in trap}
assert all(reach(p, 20, REF) for p in projections)
print(f"All {len(projections)} projected trap states reach {REF}.")
for row in ROWS:
    assert reach(REF, 20, row & LOW)
    # Explicit simulation on the full light cone. All bits beyond the
    # written integer and up to the cone edge are white. No renewal of bits.
    n = WIDTH + 4*L
    cells = [(row >> i) & 1 for i in range(n)]
    readings, prefixes = [], []
    for t in range(4*L + 1):
        if t % 4 == 0:
            readings.append(str(cells[0]))
            prefixes.append(sum(b << i for i, b in enumerate(cells[:20])))
        if t < 4*L:
            z = [int(t % 4 != 0)] + cells
            cells = [(30 >> (4*l + 2*m + r)) & 1 for l, m, r in zip(z, z[1:], z[2:])]
    assert len(cells) == WIDTH
    assert ''.join(readings) == WORD
    assert sum(b << i for i, b in enumerate(cells)) == LOCK
    assert all(q in successors(p, 20) for p, q in zip(prefixes, prefixes[1:]))
    print(f"Row {row} ({row.bit_length()} bits), initial prefix {row & LOW}.")
    print(f"Only samples 128 and 131 black through sample {L}. Prefix at {L} is {LOCK}.")
    print(f"All later samples are white, all prefixes in A. A common cone uses {n} initial cells.")
blacks = {128, 131}
slips = sorted(blacks ^ {i - 28 for i in blacks})
assert slips == [100, 103, 128, 131]
print("The only four slips start at", slips)

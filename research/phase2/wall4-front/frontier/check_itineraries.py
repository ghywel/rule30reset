"""Construct western inputs and replay the physical Rule 30 pair from scratch."""

from itertools import product
from random import Random


def targets(waits):
    """Each observation (time, site, bit) has a different leftmost input."""
    time, front = 0, 0
    goals = [(time, front - 1, 0), (time, front - 2, 0)]
    time, front = 1, -1
    for wait in waits:
        if wait == 2:
            goals.append((time, front - 1, 1))
            time += 1
        goals.extend([(time, front - 1, 0), (time, front - 2, 0)])
        time += 1
        front -= 1
    return goals


def cone(black, time, site):
    """Apex of a single cone, using scalar ordinary updates."""
    row = [int(p in black) for p in range(site - time, site + time + 1)]
    for _ in range(time):
        row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
    return row[0]


def construct(east, waits):
    black = set(east)
    assert all(p >= 2 for p in east)
    for i, (time, site, value) in enumerate(targets(waits), 1):
        first = site - time
        assert first == -i
        if cone(black, time, site) != value:
            black.add(first)
    return black


def check_physical(black, waits):
    """Independent bit-packed evolution, fixed coordinates in a padded interval."""
    length = sum(waits) + 1
    origin = 3 * length + 5
    mask = (1 << (2 * origin + 1)) - 1
    a = sum(1 << (p + origin) for p in black)
    b = a ^ (1 << origin)
    front = 0
    white_copy = 0

    def step(x):
        return ((x << 1) ^ (x | (x >> 1))) & mask

    for move in [1, *waits]:
        for tick in range(move):
            advance = tick == move - 1
            a, b = step(a), step(b)
            difference = a ^ b
            actual_front = (difference & -difference).bit_length() - 1 - origin
            if advance:
                front -= 1
            else:
                white_copy ^= 1
            assert actual_front == front
            white, other = (b, a) if white_copy else (a, b)
            assert ((white >> (origin + front)) & 1) == 0
            assert ((other >> (origin + front)) & 1) == 1
            if advance:
                assert ((white >> (origin + front)) & 3) == 0
                assert ((other >> (origin + front)) & 3) == 3


def main():
    count = 0
    # Four distinct fixed easts, including a white tail and an aperiodic sample.
    random = Random(30)
    easts = [set(), {2}, set(range(2, 23, 2)),
             {p for p in range(2, 23) if random.randrange(2)}]
    fixed_west = set()
    for east in easts:
        for n in range(8):
            for waits in product([1, 2], repeat=n):
                black = construct(east, waits)
                check_physical(black, waits)
                if not east and n == 7:
                    fixed_west.add(tuple(sorted(black)))
                count += 1
    assert len(fixed_west) == 128
    word = (1, 2, 2, 1, 2, 1)
    black = construct(set(), word)
    print(f'{count} physical pairs checked; {len(fixed_west)} distinct '
          'west rows at depth 7 for the all-white east.')
    print(f'Waits {word}, initial common black sites {sorted(black)}.')


if __name__ == '__main__':
    main()

"""Independent integer verification of the six-tick certificate, without a solver.

Each integer here is one physical row. Bits 7 and 8 are the common white
target and the old differing site on the pre-arrival row. Bit 0 is west.
"""
from itertools import product


def next_type(west, white_east, black_east):
    white = west | (white_east << 9)
    black = west | (1 << 8) | (black_east << 9)
    for lag in range(1, 7):
        # Discard the low endpoint, so bit 7-lag still represents site zero.
        white = white ^ ((white >> 1) | (white >> 2))
        black = black ^ ((black >> 1) | (black >> 2))
        site = 7 - lag
        differs = ((white ^ black) >> site) & 1
        ahead_is_white = ((white >> (site - 1)) & 1) == 0
        if differs and ahead_is_white:
            copy = black if (white >> site) & 1 else white
            return (copy >> (site + 1)) & 3
    return 0  # an unresolved crossing receives the same credit as type 00


def main():
    # State index = first eastern bit + twice the second. Subtracting
    # each next potential from the worst one gives these credits.
    credit = (0, 1507, 1566, 1520)
    needed = (60696, 127628, 135180, 129292)
    minima = [128 * max(credit)] * 4
    for white_east, black_east in product(range(128), repeat=2):
        score = sum(credit[next_type(west, white_east, black_east)] for west in range(128))
        current = white_east & 3
        if score < needed[current]:
            raise AssertionError((white_east, black_east, score, needed[current]))
        minima[current] = min(minima[current], score)
    print('2,097,152 physical cases; minimum credits in state order 00,10,01,11:', minima)


if __name__ == '__main__':
    main()

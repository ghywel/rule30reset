"""Exact single-seed check of the signed lag-two charge on two physical rays."""
from itertools import combinations


def rows_through(last_tick):
    rows = [1]
    for _ in range(last_tick):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))
    return rows


def white_or_black(rows, tick, diagonal):
    return (rows[tick] >> diagonal) & 1


def spin(rows, tick, diagonal):
    return 2 * white_or_black(rows, tick, diagonal) - 1


def ray_charge(rows, cut, tick):
    total = 0
    steps = (tick - cut) // 2
    for i in range(steps):
        earlier, first = tick - 1 - i, tick - 1 - 2 * i
        later, second = earlier + 2, first + 2
        gate_a = bool((rows[earlier] >> first) & 3)
        gate_b = bool((rows[later] >> second) & 3)
        if gate_a != gate_b:
            product = spin(rows, earlier, first-1) * spin(rows, later, second-1)
            total -= product
    return total


def main():
    rows = rows_through(4258)
    cuts = ((7, 2), (28, 4), (399, 8))
    start, stop = 4000, 4256
    charges = {}
    counts = {}
    for cut, clock in cuts:
        counts[cut] = set()
        for tick in range(start, stop):
            landing_time = tick - (tick - cut) // 2
            counts[cut].add(sum(white_or_black(rows, u, cut-1)
                                for u in range(landing_time, landing_time + clock)))
            boundary = -1
            if (tick-cut) % 2:
                boundary = spin(rows, landing_time, cut-1)
            charge = ray_charge(rows, cut, tick)
            product = spin(rows, tick, tick) * spin(rows, tick+2, tick+2)
            assert boundary + 2 * charge == product
            charges[cut, tick] = charge
        assert len(counts[cut]) == 1 and next(iter(counts[cut])) % 2 == 1
        print(f'cut {cut:3}, clock {clock}: predecessor black count {next(iter(counts[cut]))}')
    windows = 0
    for (j, p), (k, q) in combinations(cuts, 2):
        expected = next(iter(counts[k])) - (q // p) * next(iter(counts[j]))
        for a in range(start, stop-2*q+1):
            total = sum(charges[j, t] - charges[k, t] for t in range(a, a+2*q))
            assert total == expected and total % 2 == 1
            windows += 1
        print(f'{j:3} to {k:3}: {expected:+d} per {2*q} ticks')
    assert windows == 731
    print(f'{windows} sliding windows and {3*(stop-start)} ray sums')


if __name__ == '__main__':
    main()

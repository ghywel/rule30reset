"""Replay the stopped fair-bit identity with scalar Rule 30 and exact counts."""
from itertools import product
import json


def traces(east, west, horizon, depth):
    # Position zero is the current record. Bit k of west sets position -1-k.
    last_tick = horizon + depth + 1
    left = -last_tick - 2
    right = last_tick + depth + 2
    row = [(west >> (-1 - p) if p < 0 else east >> p) & 1 for p in range(left, right + 1)]
    columns = [0] * (depth + 3)  # sites -1 through depth+1
    for tick in range(last_tick + 1):
        for index in range(len(columns)):
            columns[index] |= row[index - 1 - left] << tick
        row = [l ^ (c | r) for l, c, r in zip(row, row[1:], row[2:])]
        left += 1
    return columns


def census(horizon, depth, pairs):
    west_count = 1 << horizon
    controls = sorted({word for pair in pairs for word in pair})
    pool = {word: [traces(word, west, horizon, depth) for west in range(west_count)]
            for word in controls}
    total_trials = [0] * (depth + 1)
    total_successes = [0] * (depth + 1)
    for east_x, east_y in pairs:
        trials = [0] * (depth + 1)
        successes = [0] * (depth + 1)
        active = gains = one_away = 0
        for x, y in zip(pool[east_x], pool[east_y]):
            damage = [a ^ b for a, b in zip(x, y)]
            first = (damage[0] & -damage[0]).bit_length() - 1 if damage[0] else horizon + 1
            n = min(horizon, first)
            selected = (1 << n) - 1
            gains += int(first <= horizon)
            active += (damage[1] & selected).bit_count()
            one_away += ((~damage[1]) & damage[2] & selected).bit_count()
            for j in range(depth + 1):
                east_active = (damage[j + 2] >> (j + 1)) & selected
                diagonal_toggle = (damage[j + 1] >> (j + 2)) ^ (damage[j] >> (j + 1))
                trials[j] += east_active.bit_count()
                successes[j] += (east_active & diagonal_toggle).bit_count()
        assert active == 2 * gains
        allowance = 2 if (east_x ^ east_y) & 1 else 5
        assert one_away <= west_count * allowance
        for j in range(depth + 1):
            assert trials[j] == 2 * successes[j], (east_x, east_y, j)
            total_trials[j] += trials[j]
            total_successes[j] += successes[j]
    return {'horizon': horizon, 'depth': depth, 'eastern pairs': len(pairs),
            'western words per pair': west_count, 'trials': total_trials,
            'successful physical toggles': total_successes}


if __name__ == '__main__':
    # All eastern coordinates that can affect the H=3, j=0,1 stopped counts.
    small = list(product(range(128), repeat=2))
    # Longer checks include a single flip, wide differences and equal heads.
    full = (1 << 20) - 1
    long = [(0, 1), (full, full - 1), (0, full), (21, 23), (1, 1), (1, 3),
            (0x55555, 0xaaaaa), (0x12345, 0x54321)]
    print(json.dumps([census(3, 1, small), census(10, 4, long)], indent=2))

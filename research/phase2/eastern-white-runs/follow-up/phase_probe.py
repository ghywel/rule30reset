"""Measure fixed eastern observations on four disjoint quarters of the singleton orbit."""
import json


START, STOP = 65536, 131072
QUARTER = (STOP - START) // 4
MAX_PERIOD = 256


def eastern_columns():
    """On row t, bit t+i is site i, so absent bits on both sides are white."""
    pair = bytearray()
    centre = bytearray()
    row = 1
    scalar = {0}
    for t in range(STOP + 4):
        window = (row >> t) & 7
        centre.append(window & 1)
        pair.append(window >> 1)
        if t <= 96:
            assert all(((row >> (t+i)) & 1) == (i in scalar) for i in range(-t, t+1))
            assert row.bit_length() == 2*t+1
            scalar = {i for i in range(-t-1, t+2)
                      if (i-1 in scalar) ^ ((i in scalar) or (i+1 in scalar))}
        row = (row << 2) ^ (row | (row << 1))
    return pair, centre


def events(pair, centre, start, end):
    categories = {name: [] for name in ('mark', 'pair_return', 'union', 'short_mark')}
    for t in range(start, end):
        y, z = pair[t] & 1, pair[t] >> 1
        yn, ynn = pair[t+1] & 1, pair[t+2] & 1
        mark = (y == yn == ynn == 0) or (z == 0 and y == yn)
        pair_return = pair[t] == pair[t+2]
        if mark:
            categories['mark'].append(t)
            assert not (centre[t] == 1 and centre[t+1] == 0)
            # A five-white block contains t iff its start is one of t-4,...,t.
            if all(any(pair[u] & bit for u in range(s, s+5))
                   for bit in (1, 2) for s in range(t-4, t+1)):
                categories['short_mark'].append(t)
        if pair_return:
            categories['pair_return'].append(t)
            if centre[t] == centre[t+2]:
                assert centre[t] == centre[t+1]
        if mark or pair_return:
            categories['union'].append(t)
    return categories


def summarize(ticks, start, end):
    deficits = []
    least = None
    last_first = None
    for p in range(1, MAX_PERIOD+1):
        counts = [0] * p
        first = [None] * p
        for t in ticks:
            r = t % p
            if counts[r] == 0:
                first[r] = t
            counts[r] += 1
        for r, count in enumerate(counts):
            candidate = (count, p, r)
            least = candidate if least is None else min(least, candidate)
            if not count:
                deficits.append([p, r])
            else:
                candidate = (first[r], -p, -r)
                last_first = candidate if last_first is None else max(last_first, candidate)
    first_parity = [next((t for t in ticks if t%2 == r), None) for r in (0, 1)]
    last_parity = [next((t for t in reversed(ticks) if t%2 == r), None) for r in (0, 1)]
    slowest = ([last_first[0], -last_first[1], -last_first[2]] if last_first else None)
    return dict(range=[start, end], count=len(ticks), missing=deficits,
                minimum_count_period_phase=least, latest_first_period_phase=slowest,
                first_even_odd=first_parity, last_even_odd=last_parity)


def main():
    pair, centre = eastern_columns()
    quarters = []
    for start in range(START, STOP, QUARTER):
        end = start + QUARTER
        quarters.append({name: summarize(ticks, start, end)
                         for name, ticks in events(pair, centre, start, end).items()})
    print(json.dumps(dict(cutoff=START, stop_exclusive=STOP, maximum_period=MAX_PERIOD,
                          quarters=quarters), indent=2))


if __name__ == '__main__':
    main()

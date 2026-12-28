"""Exact right-edge strike images on successive diagonals."""
import argparse


def exclusive_parity(bits, period, mask):
    """At time t, the parity of driver times 0 through t-1."""
    shift = 1
    while shift < period:
        bits ^= bits << shift
        shift *= 2
    return (bits << 1) & mask


def rotate(bits, period, mask):
    return ((bits << 1) & mask) | (bits >> (period - 1))


def planes(max_depth, max_period):
    """Yield (depth, common period, R_depth, arrivals, collisions at this depth)."""
    period = mask = current = image = 1
    previous = 0
    yield 0, period, current, image, 0
    for depth in range(1, max_depth + 1):
        driver = current | previous
        if driver.bit_count() % 2:
            if period * 2 > max_period:
                return
            driver |= driver << period
            current |= current << period
            image |= image << period
            period *= 2
            mask = (1 << period) - 1
        previous, current = current, exclusive_parity(driver, period, mask)
        left = image & current
        down = rotate(image & (mask ^ current), period, mask)
        collisions = (left & down).bit_count()
        next_image = left | down
        assert image.bit_count() == next_image.bit_count() + collisions
        yield depth, period, current, next_image, collisions
        image = next_image


def rows(width, count):
    """Independent scalar time evolution, with low bits nearest the right edge."""
    row = 1
    mask = (1 << width) - 1
    for _ in range(count):
        yield row
        row = (row ^ ((row << 1) | (row << 2))) & mask


def direct_check(depth, period, expected):
    edge = list(rows(depth + 1, 2 * period + depth + 1))
    remainder = (1 << (depth + 1)) - 1
    assert all((edge[t] ^ edge[t + period]) & remainder == 0
               for t in range(period + depth + 1))

    def arrive(launch):
        for d in range(1, depth + 1):
            launch += 1 - ((edge[launch] >> d) & 1)
        return launch

    arrivals = [arrive(a) for a in range(period + 1)]
    assert arrivals[-1] == arrivals[0] + period
    assert all(a <= b for a, b in zip(arrivals, arrivals[1:]))
    assert len({a % period for a in arrivals[:-1]}) == expected
    assert sum(a < b for a, b in zip(arrivals, arrivals[1:])) == expected


def row_lags(depth, max_lag, limits):
    """Check one entire cycle. Any walk that reaches the depth cutoff fails the check."""
    profile = list(planes(depth, limits))
    assert profile[-1][0] == depth
    period = profile[-1][1]
    edge = list(rows(depth + 1, period + max_lag + 2))
    assert all(edge[t] == edge[t + period] for t in range(max_lag + 2))
    reached = 0
    histogram = [0] * (max_lag + 1)

    def next_row(t, d):
        nonlocal reached
        assert (edge[t] >> d) & 1
        while (edge[t] >> (d + 1)) & 1:
            d += 1
        assert d + 1 <= depth, (t, d, depth)
        reached = max(reached, d + 1)
        return d + 1

    for a in range(1, period + 1):
        early = next_row(a - 1, 0)
        late = 0
        for lag in range(1, max_lag + 1):
            t = a + lag - 1
            early, late = next_row(t, early), next_row(t, late)
            if early == late:
                histogram[lag] += 1
                break
    return period, reached, histogram


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=100)
    parser.add_argument("--max-period", type=int, default=2**23)
    args = parser.parse_args()
    print("depth,period,distinct_images,collisions_at_depth")
    for depth, period, _, image, collisions in planes(args.depth, args.max_period):
        count = image.bit_count()
        if depth <= 24:
            direct_check(depth, period, count)
        print(depth, period, count, collisions, sep=",")
    period, reached, histogram = row_lags(64, 13, args.max_period)
    print(f"Row lags through 13, period {period}, maximum depth reached {reached}")
    print("lag,first_mergers_in_period")
    for lag, count in enumerate(histogram[1:], start=1):
        print(lag, count, sep=",")


if __name__ == "__main__":
    main()

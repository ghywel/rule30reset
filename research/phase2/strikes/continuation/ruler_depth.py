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


def row_lags(depth, max_lag, max_period):
    """Check all launch phases that can survive lag one.

    An older walk beyond the depth cap cannot meet the later walk while the
    latter stays inside. Count every unresolved later walk explicitly.
    """
    if depth < 1:
        raise ValueError("The strip must include depth one.")
    profile = list(planes(depth, max_period))
    if profile[-1][0] != depth:
        raise ValueError("The common period exceeds the requested limit.")
    period = profile[-1][1]
    edge = list(rows(depth + 1, period + max_lag + 2))
    assert period % 2 == 0
    assert all(edge[t] == edge[t + period] for t in range(max_lag + 2))
    assert all((edge[t] >> 1) & 1 == t % 2 for t in range(period))
    reached = unresolved = 0
    histogram = [0] * (max_lag + 1)
    histogram[1] = period // 2

    def next_row(t, position):
        if position is None:
            return None
        assert (edge[t] >> position) & 1
        while position < depth and (edge[t] >> (position + 1)) & 1:
            position += 1
        return None if position == depth else position + 1

    for a in range(2, period + 1, 2):
        early = next_row(a - 1, 0)
        early_exit = a - 1 if early is None else None
        late = 0
        for lag in range(1, max_lag + 1):
            t = a + lag - 1
            early, late = next_row(t, early), next_row(t, late)
            if early is None and early_exit is None:
                early_exit = t
            if late is None:
                if early_exit == t:
                    histogram[lag] += 1
                else:
                    assert early_exit is not None and early_exit < t
                    unresolved += 1
                break
            reached = max(reached, late)
            if early == late:
                histogram[lag] += 1
                break
    return period, reached, histogram, unresolved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=100)
    parser.add_argument("--max-period", type=int, default=2**23)
    parser.add_argument("--lag-depth", type=int, default=42)
    parser.add_argument("--max-lag", type=int, default=13)
    args = parser.parse_args()
    print("depth,period,distinct_images,collisions_at_depth")
    for depth, period, _, image, collisions in planes(args.depth, args.max_period):
        count = image.bit_count()
        if depth <= 24:
            direct_check(depth, period, count)
        print(depth, period, count, collisions, sep=",")
    period, reached, histogram, unresolved = row_lags(args.lag_depth, args.max_lag, args.max_period)
    print(f"Row lags through {args.max_lag}, period {period}, deepest later arrival {reached}")
    print(f"Unresolved launch phases: {unresolved}")
    print("lag,first_mergers_in_period")
    for lag, count in enumerate(histogram[1:], start=1):
        print(lag, count, sep=",")


if __name__ == "__main__":
    main()

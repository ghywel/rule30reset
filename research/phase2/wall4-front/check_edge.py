"""Check the damage strip against direct site updates from explicit initial rows."""


def step(row):
    return {
        i for i in range(min(row, default=0) - 1, max(row, default=0) + 2)
        if (i - 1 in row) ^ ((i in row) or (i + 1 in row))
    }


def check_edge(h, eastern_word, western_word):
    row = {i for i in range(1, 2 * h) if eastern_word >> (i - 1) & 1}
    row.update(-i for i in range(1, 4) if western_word >> (i - 1) & 1)
    other = row ^ {0}
    all_toggle = True
    all_hold = True
    for t in range(h):
        difference = row ^ other
        assert max(difference) == t
        before = t - 1 in difference
        exterior = t + 1 in row
        row, other = step(row), step(other)
        after = t in (row ^ other)
        assert (before != after) == (not exterior)
        all_toggle &= before != after
        all_hold &= before == after
    assert all_toggle == (eastern_word == 0)
    assert all_hold == (eastern_word == 1)


def check_hearing(ticks):
    seed, middle, next_seed = {0}, {0, 1}, {-1, 0, 1}
    centre = []
    changes = []
    for _ in range(ticks):
        centre.append(0 in seed)
        east = 0 in (seed ^ middle)
        west = 0 in (middle ^ next_seed)
        changes.append(east ^ west)
        seed, middle, next_seed = step(seed), step(middle), step(next_seed)
    for p in range(1, 33):
        for t in range(ticks - p):
            assert (sum(changes[t:t+p]) % 2 == 1) == (centre[t] != centre[t+p])


if __name__ == "__main__":
    count = 0
    for h in range(1, 7):
        for eastern_word in range(1 << (2 * h - 1)):
            for western_word in (0, 5, 7):
                check_edge(h, eastern_word, western_word)
                count += 1
    check_hearing(512)
    print(f"{count} forward edge checks; singleton hearing identity at all lags 1..32 through age 511")

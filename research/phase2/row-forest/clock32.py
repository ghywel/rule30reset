"""Replay the registered finite M269 sweep test in the physical singleton's final phases."""
import hashlib
import json

LAST_WHEEL = 200_000
START = 300_000
CLOCK = 32


def final_phases():
    """Bit w is the cell at column w-t on tick t. Track wheels 0 through LAST_WHEEL."""
    width = LAST_WHEEL + 1
    mask = (1 << width) - 1
    size = (width + 7) // 8
    row = 1
    phases = [b""] * CLOCK
    for tick in range(START + CLOCK + 1):
        if START <= tick < START + CLOCK:
            phases[tick % CLOCK] = row.to_bytes(size, "little")
        if tick == START + CLOCK:
            assert phases[tick % CLOCK] == row.to_bytes(size, "little"), "no prefix return"
            break
        row = ((row << 2) ^ ((row << 1) | row)) & mask
    low = width
    for phase, values in enumerate(phases):
        diff = int.from_bytes(values, "little") ^ int.from_bytes(phases[(phase + 16) % CLOCK], "little")
        if diff:
            low = min(low, (diff & -diff).bit_length() - 1)
    assert low == 87867
    return low, phases


def sweep(low, phases):
    # After d columns, root s has age s+u[s%32]. Its next wheel is d+u.
    u = [0] * CLOCK
    extrema = {r: [None, None] for r in (1, 17)}
    first_merge = {}
    first_split = None
    boundary = {}
    at_split = None
    depth = 0
    while max(depth + delay for delay in u) <= LAST_WHEEL:
        old = u.copy()
        for r, delay in enumerate(old):
            w = depth + delay
            if w >= low and r not in boundary:
                boundary[r] = [depth, w]
            word = phases[(r + delay) % CLOCK]
            black = (word[w // 8] >> (w % 8)) & 1
            u[r] += 1 - black
        depth += 1
        # The preceding root is one column behind at the same physical cut.
        heights = [1 + u[r] - old[r - 1] for r in range(CLOCK)]
        assert min(heights) >= 0
        assert sum(heights) == CLOCK + sum(after-before for after, before in zip(u, old))
        for r, height in enumerate(heights):
            if r in first_merge:
                assert height == 0
            elif height == 0:
                first_merge[r] = depth
        if depth == 706:
            assert heights[1] == heights[17] == 23
            assert sorted(set(range(CLOCK)) - set(first_merge)) == [1, 17]
        if depth >= 706:
            for r, limits in extrema.items():
                h = heights[r]
                limits[0] = h if limits[0] is None else min(limits[0], h)
                limits[1] = h if limits[1] is None else max(limits[1], h)
            if first_split is None and heights[1] != heights[17]:
                first_split = depth
                at_split = [heights[1], heights[17]]
    return {
        "last_common_depth": depth,
        "first_unequal_free_heights": [first_split, at_split],
        "free_heights_at_last_depth": [heights[1], heights[17]],
        "free_height_ranges_from_706": extrema,
        "first_merge_by_root_mod_32": first_merge,
        "first_reads_at_or_beyond_clock_change": boundary,
    }


if __name__ == "__main__":
    low, phases = final_phases()
    result = sweep(low, phases)
    result.update(last_wheel=LAST_WHEEL, start_tick=START, clock=CLOCK, first_32=low,
                  phase_rows_sha256=hashlib.sha256(b"".join(phases)).hexdigest())
    print(json.dumps(result, indent=2))

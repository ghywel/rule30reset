"""Two single flips relative to the same seed. No simulation at import time."""
import json
from itertools import combinations
from pathlib import Path

HORIZON = 1024
OFF = HORIZON + 1
FLIPS = range(3, 129)


def step(row):
    return (row << 1) ^ (row | (row >> 1))


def main():
    baseline = [1 << OFF]
    for _ in range(HORIZON):
        baseline.append(step(baseline[-1]))

    # The offset leaves the entire western light cone above bit zero.
    # Integers grow to the east, so there is no eastern truncation.
    edges, hearings = {}, {}
    for n in FLIPS:
        row = baseline[0] | (1 << (OFF + n))
        path = []
        for t, reference in enumerate(baseline):
            difference = row ^ reference
            assert difference
            edge = (difference & -difference).bit_length() - 1 - OFF
            path.append(edge)
            if (difference >> OFF) & 1:
                assert edge == 0 and t > 0 and path[-2] == 1
                hearings[n] = t
                break
            assert edge > 0
            row = step(row)
        edges[n] = path

    # Independent C first-hearing control from K127, including the cap.
    previous = json.loads(Path(__file__).with_name("doors-results.json").read_text())
    reference = {r[0]: r[1] for r in previous["rows"]}
    for n in FLIPS:
        prior = reference[n]
        assert hearings.get(n) == (prior if 0 <= prior <= HORIZON else None)

    pairs = joined = split = rejoined = last_equal = terminal_equal = terminal_only = 0
    endpoint_escape = horizon_censored = split_steps = blocked_splits = 0
    first_witness = None
    for n, m in combinations(FLIPS, 2):
        pairs += 1
        cutoff = min(hearings.get(n, HORIZON+1), hearings.get(m, HORIZON+1))
        horizon_censored += cutoff > HORIZON
        endpoint = min(cutoff, HORIZON)
        last = min(cutoff-1, HORIZON)
        u, v = edges[n], edges[m]
        at_end = u[endpoint] == v[endpoint]
        terminal_equal += at_end
        first = gap = again = None
        same = False
        for t in range(last+1):
            now = u[t] == v[t]
            if now and first is None:
                first = t
            elif same and not now:
                if gap is None:
                    gap = t
                split_steps += 1
                blocked_splits += (baseline[t-1] >> (OFF + u[t-1] - 1)) & 1
            elif now and gap is not None and again is None:
                again = t
            same = now
        last_equal += same
        terminal_only += at_end and first is None
        if first is not None:
            joined += 1
            split += gap is not None
            rejoined += again is not None
            endpoint_escape += gap is None and not at_end and cutoff <= HORIZON
            if gap is not None and first_witness is None:
                first_witness = dict(flips=[n,m], join=[first,u[first]],
                                     split=[gap,u[gap],v[gap]],
                                     rejoin=([again,u[again]] if again is not None else None),
                                     cutoff=cutoff)
    assert blocked_splits == split_steps
    print(json.dumps(dict(flip_range=[FLIPS.start,FLIPS.stop-1], horizon=HORIZON,
              paths_heard=len(hearings), pairs=pairs, cutoff_beyond_horizon=horizon_censored,
              joined_before_cutoff=joined, split_before_cutoff=split, rejoined_before_cutoff=rejoined,
              equal_at_last_prehearing_tick=last_equal, equal_at_endpoint=terminal_equal,
              first_join_at_hearing_only=terminal_only,
              first_split_at_hearing_only=endpoint_escape, all_split_transitions=split_steps,
              splits_after_black_parent=blocked_splits, first_witness=first_witness), indent=2))


if __name__ == "__main__":
    main()

"""Recover the centre from 13 streams of 101 sightings and one terminal state.

Bit 0 is west. An observation has one bit per possible 101 in 15 cells.
The decoder receives observations and a terminal state, no actual rows.
"""
from functools import lru_cache

LOW = (1 << 14)-1


def mask(w):
    return w & ~(w >> 1) & (w >> 2)


def state(w):
    return (w & LOW) | ((w | (w << 1)) & (1 << 14))


def lifts(s):
    if s & (1 << 13):
        assert s & (1 << 14)
        return s, s & LOW
    return (s,)


@lru_cache(maxsize=32768)
def predecessors(child):
    """Pick the last two parent bits, then invert all 13 interior equations."""
    result = []
    for a in (0, 1):
        for b in (0, 1):
            # a,b are the two easternmost parent bits in west-to-east order.
            if b and (child >> 14) != (a ^ 1):
                continue
            # If b is white the exterior cell sets the last output freely.
            # The exterior west cell likewise sets the first output freely.
            w = a + 2*b
            for j in range(13, 0, -1):
                w = 2*w + (((child >> j) & 1) ^ int(bool(w & 3)))
            result.append((w, mask(w)))
    return result


def undo(s, six):
    """Use every possible history. The survivor at the latest tick is unique
    after normalization, though older cells in this window may still vary."""
    assert len(six) == 6
    paths = {(w, state(w)) for v in lifts(s)
             for w, m in predecessors(v) if m == six[-1]}
    for expected in reversed(six[:-1]):
        paths = {(w, answer) for v, answer in paths
                 for w, m in predecessors(v) if m == expected}
    answers = {answer for _, answer in paths}
    if len(answers) != 1:
        raise ValueError(f"Expected one possible state, found {len(answers)}")
    return answers.pop()


def recover(observations, endpoint):
    """For N masks return normalized states at ticks 5 through N-1 in order."""
    backwards = []
    for t in range(len(observations)-1, 4, -1):
        endpoint = undo(endpoint, observations[t-5:t+1])
        backwards.append(endpoint)
    return backwards[::-1]


def instance(n):
    """Independent forward Rule 30, left edge first. Observe sites -7..7."""
    row, result = 1, []
    for t in range(n+1):
        result.append(((row << 7) >> t) & 32767)
        row = (row << 2) ^ ((row << 1) | row)
    return result


if __name__ == "__main__":
    n = 4096
    actual = instance(n)
    observations = [mask(w) for w in actual[:-1]]
    decoded = recover(observations, state(actual[-1]))
    assert decoded == list(map(state, actual[5:-1]))
    print("ticks 5 through", n-1, "exact", len(decoded)*14, "raw cells")
    print("centre from age 5", ''.join(str(w >> 7 & 1) for w in decoded[:64]))
    print("terminal state", format(state(actual[-1]), "015b"))

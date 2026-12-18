"""Finite diagnostics for R243. Time, depth and choice indices all begin at 0."""
from collections import Counter
from itertools import product
import json

X = (3, 5, 5, 5)
Y = X + (3, 5, 5, 5, 5, 5)
def encode(gaps):
    tape = "".join("0" + "1" * (2*g-1) for g in gaps)
    assert len(tape) == 128
    return int(tape[::-1], 2)

BLOCK = (encode(X+Y), encode(Y+X))
CHUNK = (1 << 128) - 1
assert BLOCK[0] ^ BLOCK[1] == sum(1 << i for i in (78, 82, 88, 92))


def trace(order):
    return sum(BLOCK[b] << (128*i) for i, b in enumerate(order))


def seed(mask, ticks):
    a, b, result = 0, mask, 0
    for j in range(ticks):
        result |= (b & 1) << j
        a, b = b, (b >> 1) ^ (b | a)
    return result


def forward(row, ticks):
    answer = 0
    for t in range(ticks):
        answer |= (row & 1) << t
        row = (row >> 1) ^ (row | (row << 1))
    return answer


def erasure(mask, n, k):
    # Schedules agree at every tick from s, regardless of their common future.
    # At depth j both columns are known through tick s-1 if j+s <= 128*n.
    s = 128*k + 93
    window = (1 << s) - 1
    a, b = 0, mask
    c, d = 0, mask ^ ((BLOCK[0] ^ BLOCK[1]) << (128*k))
    for j in range(128*n - s + 1):
        if not ((a ^ c) | (b ^ d)) & window:
            return j
        a, b, c, d = b, (b >> 1) ^ (b | a), d, (d >> 1) ^ (d | c)
    return None


def census(n):
    weights, waiting, forced, endpoints = [], [], [], []
    for prior in product((0, 1), repeat=n-1):
        ticks = 128*n
        chunks = []
        for choice in (0, 1):
            mask = trace(prior + (choice,))
            row = seed(mask, ticks)
            if n <= 6 or not any(prior) or all(prior):
                assert forward(row, ticks) == mask
            chunks.append(row >> (ticks-128))
            weights.append(row.bit_count())
            endpoints.append((row.bit_length(), prior + (choice,)))
        diff = chunks[0] ^ chunks[1]
        assert (diff & -diff) == 1 << 78
        chunk = chunks[(chunks[0] >> 78) & 1]
        assert chunk & (1 << 78) == 0
        forced.append(chunk.bit_count())
        waiting.append((chunk & -chunk).bit_length()-1 if chunk else 128)
    return dict(n=n, least_mass=min(weights), least_width=min(endpoints)[0],
                min_forced_weight=min(forced), latest_first_black=max(waiting),
                early=len(waiting)-sum(t >= 78 for t in waiting), prefixes=len(waiting),
                all_white=waiting.count(128))


def cuts(n):
    for k in range(n):
        counts = Counter(erasure(trace(order), n, k)
                         for order in product((0, 1), repeat=n) if order[k] == 0)
        closed = [v for v in counts if v is not None]
        yield dict(k=k, pairs=2**(n-1), open=counts[None], distinct_depths=len(closed),
                   earliest=min(closed, default=None), latest=max(closed, default=None))


if __name__ == "__main__":
    print(json.dumps(dict(census=[census(n) for n in range(1, 13)], cuts=list(cuts(10))), indent=1))

"""Sharp rank of two ten-tick extensions with one common physical parent.

Run beside pair_rank_replay.py. The first image is a set of ten-bit suffixes.
The second stage uses ONE shared evolved parent, with overlaps of the full
twenty new output bits removed. Strict upper-bound pruning retains a witness.
"""
from functools import lru_cache

import numpy as np

from pair_rank_replay import WIDTH, WORDS, drive_states, make_layers


def advance(row, ticks=WIDTH):
    # Moving coordinates are numbered from the inner end.
    for _ in range(ticks):
        row = (row >> 2) ^ ((row >> 1) | row)
    return row


def compatible_parent(code, middle):
    # Select the bits of the first parent U in increasing order. The first
    # 20 give the entire first driver; the next 20 prescribe R^10 U mod 2^20.
    value = 0
    for t in range(WIDTH):
        letter = (code >> (2 * (WIDTH - 1 - t))) & 3
        choices = [value | (pair << (2*t)) for pair in range(4)]
        matches = [x for x in choices if advance(x, t) & 3 == letter]
        assert len(matches) == 1
        value = matches[0]
    for i in range(2 * WIDTH):
        if ((advance(value) ^ middle) >> i) & 1:
            value |= 1 << (2 * WIDTH + i)
        assert (advance(value) ^ middle) & ((1 << (i+1)) - 1) == 0
    return value


def direct_count(parent):
    inputs = (np.uint64(parent) << WIDTH) + np.arange(WORDS, dtype=np.uint64)
    children = np.unique(advance(inputs))
    grand_inputs = (children[:, None] << WIDTH) + np.arange(WORDS, dtype=np.uint64)
    return len(children), len(np.unique(advance(grand_inputs)))


def search():
    links, states, _, first = make_layers()
    membership = [sum(1 << x for x in group) for group in states]
    ranks = np.array([len(group) for group in states], dtype=np.int16)
    # Table entry is the exact induced final image of the ten new cells
    # when the driving parent's low twenty bits are low*1024+z.
    induced = np.empty((WORDS, WORDS), dtype=np.int32)
    for low in range(0, WORDS, 32):
        cases = np.arange(low * WORDS, (low+32)*WORDS, dtype=np.uint32)
        for node in drive_states(cases, links):
            pass
        induced[low:low+32] = node.reshape(-1, WORDS)
    costs = ranks[induced]
    independent = costs.max(axis=0).tolist()
    outer_bound = [sum(independent[z] for z in group) for group in states]
    assert max(outer_bound) == 174

    @lru_cache(maxsize=32768)
    def middles(low, z):
        # Vector of middle ten output bits, indexed by the high ten bits of V.
        shared = (np.arange(WORDS, dtype=np.uint32) << WIDTH) | low
        return (advance((shared << WIDTH) | z) & (WORDS-1)).astype(np.uint16)

    def fixed_high(middle, masks):
        union = {}
        for m, mask in zip(middle, masks):
            union[m] = union.get(m, 0) | mask
        return sum(s.bit_count() for s in union.values())

    white_children, best = direct_count(0)
    winner = (0, 0)
    print("all-white physical control:", white_children, best, flush=True)
    scan = sorted(range(len(states)), key=outer_bound.__getitem__, reverse=True)
    visited_images = visited_lows = visited_highs = 0
    best_shared_low = 0
    for state_id in scan:
        if outer_bound[state_id] <= best:
            break
        group = states[state_id]
        by_low = costs[:, list(group)].sum(axis=1)
        best_shared_low = max(best_shared_low, int(by_low.max()))
        visited_images += 1
        for low_idx in np.argsort(-by_low):
            low = int(low_idx)
            bound = int(by_low[low])
            if bound <= best:
                break
            visited_lows += 1
            mids = np.stack([middles(low, z) for z in group], axis=1)
            masks = [membership[induced[low, z]] for z in group]
            for high, row in enumerate(mids):
                visited_highs += 1
                actual = fixed_high(row, masks)
                if actual > best:
                    v = (high << WIDTH) | low
                    parent = compatible_parent(first[state_id], v)
                    check = direct_count(parent)
                    assert check == (len(group), actual), (check, len(group), actual)
                    best = actual
                    winner = (first[state_id], v)
                    print("witness:", best, "code", first[state_id],
                          "V", v, "U", parent, "upper", bound, flush=True)
                if actual == bound:
                    break
        if visited_images % 2000 == 0:
            print("progress:", visited_images, visited_lows, visited_highs,
                  "upper", outer_bound[state_id], "lower", best, flush=True)
    # Every omitted image had independent cap at most best. Both maxima
    # are exact: an attained physical rank is a lower bound for either.
    parent = compatible_parent(*winner)
    assert direct_count(parent)[1] == best
    print("exact shared-low upper:", max(best_shared_low, best), flush=True)
    print("exact physical two-stage maximum:", best, flush=True)
    print("outer images, surviving lows, tested highs:",
          visited_images, visited_lows, visited_highs, flush=True)
    print("witness first drive, common V, parent U:", *winner, parent, flush=True)


if __name__ == "__main__":
    search()

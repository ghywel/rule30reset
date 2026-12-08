"""Exact maximum single-flip matching in each physical adjacent-past fibre.

Seed bit 0 is the target, bit j is the site j steps east, and the highest
bit is site -1. The ring has 2*t+2 sites; this complete physical cone has
no wraparound influence on the word or target. Packed pair digits are
2*west+centre in chronological order. Tied classes use white as minority.
"""
import argparse
from collections import deque
import json

import numpy as np

from front_check import evolve


def maximum_matching(left, neighbours):
    """Augment along alternating paths, then certify optimality by a vertex cover."""
    mate_left = {}
    mate_right = {}
    for root in left:
        queue = deque([root])
        visited_left = {root}
        incoming = {}
        end = None
        while queue and end is None:
            u = queue.popleft()
            for v in neighbours[u]:
                if v in incoming:
                    continue
                incoming[v] = u
                if v not in mate_right:
                    end = v
                    break
                w = mate_right[v]
                if w not in visited_left:
                    visited_left.add(w)
                    queue.append(w)
        while end is not None:
            u = incoming[end]
            old = mate_left.get(u)
            mate_left[u] = end
            mate_right[end] = u
            end = old

    reach_left = set(left).difference(mate_left)
    reach_right = set()
    queue = deque(sorted(reach_left))
    while queue:
        u = queue.popleft()
        for v in neighbours[u]:
            if v not in reach_right:
                reach_right.add(v)
                assert v in mate_right
                w = mate_right[v]
                if w not in reach_left:
                    reach_left.add(w)
                    queue.append(w)
    cover_left = set(left).difference(reach_left)
    assert len(cover_left) + len(reach_right) == len(mate_left)
    assert all(u in cover_left or v in reach_right for u in left for v in neighbours[u])
    assert len(mate_right) == len(mate_left)
    assert all(v in neighbours[u] and mate_right[v] == u for u, v in mate_left.items())
    return mate_left, reach_left, reach_right


def exact(t):
    width = 2*t + 2
    seeds = np.arange(1 << width, dtype=np.uint32)
    row = seeds
    history = np.zeros_like(seeds)
    for _ in range(t):
        history = (history << 2) | (((row >> (width-1)) & 1) << 1) | (row & 1)
        row = evolve(row, width)
    answer = row & 1
    counts = np.bincount((history << 1) | answer, minlength=2*4**t).reshape(-1, 2)
    minority = np.minimum(counts[:, 0], counts[:, 1])
    minority_colour = counts[:, 1] < counts[:, 0]
    left = np.flatnonzero(answer == minority_colour[history])
    neighbours = {int(u): [] for u in left}
    best = np.zeros_like(minority)
    for j in range(1, t+1):
        v = left ^ (1 << j)
        eligible = (history[left] == history[v]) & (answer[left] != answer[v])
        per_word = np.bincount(history[left[eligible]], minlength=4**t)
        best = np.maximum(best, per_word)
        for u, other in zip(left[eligible].tolist(), v[eligible].tolist()):
            neighbours[u].append(other)
    matched, seen_left, seen_right = maximum_matching(left.tolist(), neighbours)
    matched_counts = np.bincount(history[np.fromiter(matched, dtype=np.int64)], minlength=4**t)
    assert np.all(best <= matched_counts) and np.all(matched_counts <= minority)
    failed = np.flatnonzero(matched_counts < minority)
    witness = None
    if failed.size:
        w = int(failed[0])
        subset = sorted(u for u in seen_left if history[u] == w)
        isolated = next((u for u in subset if not neighbours[u]), None)
        if isolated is not None:
            subset = [isolated]
        boundary = sorted({v for u in subset for v in neighbours[u]})
        assert all(v in seen_right and history[v] == w for v in boundary)
        assert len(subset) > len(boundary)
        witness = {
            "word": format(w, f"0{2*t}b"), "white": int(counts[w, 0]),
            "black": int(counts[w, 1]), "minority_colour": int(minority_colour[w]),
            "matched": int(matched_counts[w]), "hall_seeds": subset,
            "all_single_flip_neighbours": boundary,
        }
    return (t, len(seeds), int(best.sum()), len(matched), int(minority.sum()),
            len(failed), sum(not neighbours[u] for u in neighbours), witness)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=8, choices=range(1, 11))
    args = parser.parse_args()
    print("t\tcones\tbest_by_word\tmaximum_matching\tbayes_errors\tdeficient_words\t"
          "isolated_minority_seeds\tfirst_deficient_word_hall_witness")
    for t in range(1, args.last+1):
        *counts, witness = exact(t)
        print(*counts, json.dumps(witness, separators=(",", ":")), sep="\t", flush=True)

"""Exhaust every physical pair cone through nine updates and check the flip bridge.

The ring has width 2L+2. The two-column observation fits exactly. Each
single-site <= L first-hit event also fits without a periodic copy of the
flipped site reaching the test site.
"""
import argparse
import math
import numpy as np


def evolve(row, width):
    mask = (1 << width) - 1
    left = ((row << 1) & mask) | (row >> (width-1))
    right = (row >> 1) | ((row & 1) << (width-1))
    return left ^ (row | right)


def check(L):
    width = 2*L+2
    size = 1 << width
    inputs = np.arange(size, dtype=np.uint32)
    row = inputs.copy()
    words = np.zeros_like(row)
    damage = np.zeros_like(row)
    centre_word = np.zeros_like(row)
    for t in range(L+1):
        words = (words << 2) | ((row >> (width-1)) << 1) | (row & 1)
        centre_word = (centre_word << 1) | (row & 1)
        damage |= row ^ row[inputs ^ 1]
        row = evolve(row, width)
    counts = np.bincount(words, minlength=size)
    mass = counts[counts != 0]
    H = math.fsum(float(m)*math.log2(size/int(m)) for m in mass) / size
    collision_num = sum(int(m)**2 for m in mass)
    # Fix the initial west, including the westernmost cone input. Group by
    # the physical centre word obtained after independently varying the east.
    west = (inputs >> (L+1)) << 1 | (inputs & 1)
    _, cond_mass = np.unique((west << L) | (centre_word & ((1<<L)-1)), return_counts=True)
    assert collision_num == sum(int(m)**2 for m in cond_mass)
    assert sorted(mass) == sorted(cond_mass)
    physical_hits = 0
    for j in range(1, L+1):
        pivots = words != words[inputs ^ (1<<j)]
        # Translate the environment for each j, as in eastern_pivotal_iff.
        translated = (inputs >> j) | ((inputs & ((1<<j)-1)) << (width-j))
        hits = (damage[translated] >> (width-j)) & 1
        assert np.array_equal(pivots, hits)
        physical_hits += int(hits.sum())
    for j in [0, *range(L+1,width)]:
        assert np.all(words != words[inputs ^ (1<<j)])
    G = H-(L+2)
    S = collision_num / (1 << (3*L+2))
    assert -math.log2(S) <= G + 1e-12 and G <= physical_hits/size + 1e-12
    print(f"{L}\t{size}\t{len(mass)}\t{collision_num}\t{physical_hits}\t"
          f"{-math.log2(S):.9f}\t{G:.9f}\t{physical_hits/size:.9f}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--last", type=int, default=9, choices=range(1,11))
    args = ap.parse_args()
    print("L\tcones\tpair_words\tcollision_numerator\trecord_sum\t-log2S\tG\tmean_record")
    for horizon in range(1, args.last+1):
        check(horizon)

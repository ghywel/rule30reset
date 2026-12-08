"""Exact eastern-bit information and unique decoding on uniformly enumerated physical cones."""
import argparse
import math

import numpy as np
from front_check import evolve


def binary_classes(keys, black):
    _, group = np.unique(keys, return_inverse=True)
    both = np.bincount(group)
    ones = np.bincount(group[black], minlength=both.size)
    zeros = both-ones
    forced = (both[(ones==0) | (zeros==0)]).sum()
    entropy = 0.0
    for colour in (zeros,ones):
        present = colour != 0
        entropy += np.sum(colour[present] * np.log2(both[present]/colour[present]))
    return int(forced),float(entropy)/len(keys)


def report(L):
    n = 2*L+2
    size = 1 << n
    seeds = np.arange(size,dtype=np.uint32)
    row = seeds.copy()
    word = np.zeros_like(seeds)
    for _ in range(L+1):
        word = (word << 2) | ((row >> (n-1)) << 1) | (row & 1)
        row = evolve(row,n)
    west = ((seeds >> (L+1)) << 1) | (seeds & 1)
    _,first,group,occupancy = np.unique(word,return_index=True,return_inverse=True,return_counts=True)
    assert np.array_equal(west,west[first][group])
    H = np.sum(occupancy*np.log2(size/occupancy))/size
    prefix = word.astype(np.uint64) << L
    east = (seeds >> 1) & ((1<<L)-1)
    contributions = []
    hits = []
    forced_total = 0
    for j in range(1,L+1):
        flip = 1 << j
        black = (seeds & flip) != 0
        forced,h_next = binary_classes(prefix | (east & ((1 << (j-1))-1)),black)
        forced_total += forced
        one_known = int(np.count_nonzero(word != word[seeds ^ flip]))
        _,h_final = binary_classes(prefix | (east & ((1<<L)-1-(1<<(j-1)))),black)
        assert abs(h_final-(1-one_known/size)) < 1e-11
        assert forced/size <= 1-h_next+1e-11 <= one_known/size+2e-11
        contributions.append(1-h_next)
        hits.append(one_known)
    G = H-(L+2)
    assert abs(math.fsum(contributions)-G)<1e-11
    mean_record = sum(hits)/size
    joint = np.sum(occupancy*np.log2(occupancy))/size
    one_by_one = L-mean_record
    dependence = joint-one_by_one
    assert abs(mean_record-G-dependence)<1e-11
    print(L,size,forced_total,f"{forced_total/size:.9f}",f"{G:.9f}",f"{mean_record:.9f}",
          f"{dependence:.9f}",",".join(f"{g:.9f}" for g in contributions),sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=9,choices=range(1,11))
    args = parser.parse_args()
    print("L\tcones\tforced_tally\tmean_forced\tG\tmean_record\tposterior_dependence\tinformation_by_depth")
    for L in range(1,args.last+1):
        report(L)

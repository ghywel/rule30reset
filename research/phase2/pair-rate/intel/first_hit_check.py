"""Exhaust fair cones and compare first arrivals with the optimal pair forecast."""
import argparse
from fractions import Fraction
import math
import numpy as np

from front_check import evolve


def count(t):
    width = 2*t+2
    size = 1 << width
    inputs = np.arange(size, dtype=np.uint32)
    row = inputs.copy()
    word = np.zeros_like(row)
    seen = np.zeros_like(row)
    for _ in range(t):
        word = (word << 2) | ((row >> (width-1)) << 1) | (row & 1)
        seen |= row ^ row[inputs ^ 1]
        row = evolve(row, width)
    answer = row & 1
    new_hits = (row ^ row[inputs ^ 1]) & ~seen
    west = new_hits >> (width-t)
    assert np.all((west & (west-1)) == 0)
    counts = [int(np.count_nonzero(west & (1 << (t-j)))) for j in range(1,t+1)]
    pairs = np.bincount((word << 1) | answer, minlength=2*4**t).reshape(-1,2)
    error = int(np.minimum(pairs[:,0],pairs[:,1]).sum())
    predict = (pairs[:,1] > pairs[:,0]).astype(np.uint32)
    wrong = answer ^ predict[word]
    for j,k in enumerate(counts,1):
        rival = inputs ^ (1 << j)
        hit = (word == word[rival]) & (answer != answer[rival])
        assert int(hit.sum()) == k
        assert np.all((wrong + wrong[rival])[hit] == 1)
    gain = Fraction(sum(counts),size)
    modal = Fraction(max(counts),size)
    err = Fraction(error,size)
    entropy = math.fsum(float(m)*math.log2((a+b)/m) for a,b in pairs[pairs.sum(axis=1)>0]
                        for m in (a,b) if m)/size
    assert gain/t <= modal <= 2*err and 2*float(err) <= entropy+1e-12
    return counts,size,gain,modal,err,entropy


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=9,choices=range(1,11))
    args = parser.parse_args()
    print("t\tcones\tfirst_arrival_counts_by_depth\tmean_gain\tmodal_first_hit\tbayes_error\tconditional_bits\tcumulative_modal_floor")
    cumulative = Fraction(0)
    for t in range(1,args.last+1):
        counts,size,gain,modal,err,entropy = count(t)
        cumulative += modal
        print(t,size,",".join(map(str,counts)),gain,modal,err,f"{entropy:.9f}",cumulative,sep="\t")

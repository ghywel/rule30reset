"""First-arriving single flips, with the source depth chosen from the observed pair past."""
import argparse
from fractions import Fraction
import numpy as np
from front_check import evolve


def score(t):
    width = 2*t+2
    seeds = np.arange(1 << width,dtype=np.uint32)
    history = np.zeros_like(seeds)
    row = seeds
    for _ in range(t):
        history = (history << 2) | ((row >> (width-1)) << 1) | (row & 1)
        row = evolve(row,width)
    target = row & 1
    pairs = np.bincount((history << 1) | target,minlength=2*4**t).reshape(-1,2)
    minority = np.minimum(pairs[:,0],pairs[:,1])
    best = np.zeros_like(minority)
    fixed = 0
    for j in range(1,t+1):
        rival = seeds ^ (1 << j)
        arrived = (history == history[rival]) & (target != target[rival])
        counts = np.bincount(history[arrived],minlength=4**t)
        assert np.all(counts <= 2*minority)
        best = np.maximum(best,counts)
        fixed = max(fixed,int(counts.sum()))
    denominator = len(seeds)
    errors = 2*int(minority.sum())
    adaptive = int(best.sum())
    assert fixed <= adaptive <= errors
    print(t,denominator,fixed,adaptive,errors,Fraction(fixed,denominator),
          Fraction(adaptive,denominator),f"{adaptive/errors:.8f}",sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=10,choices=range(1,11))
    args = parser.parse_args()
    print("t\tcones\tbest_fixed\tbest_from_past\ttwice_bayes_errors\tfixed_rate\tadaptive_rate\tfraction_of_error_bound")
    for t in range(1,args.last+1):
        score(t)

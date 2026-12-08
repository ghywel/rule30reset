"""Check the all-length three-versus-one face on each finite physical cone."""
import argparse
import numpy as np
from front_check import evolve


def corner(L):
    width = 2*L+2
    free = (1 << (L-1)) | (1 << L)
    inputs = np.arange(1 << width,dtype=np.uint32)
    rows = inputs[(inputs & free)==0]
    assignments = rows[:,None] | np.array([0,1<<(L-1),1<<L,free],dtype=np.uint32)
    candidate = ((assignments >> (L-2)) & 1).astype(bool)
    state = assignments
    words = np.zeros_like(assignments)
    for t in range(L+1):
        if 1 <= t < L:
            candidate &= ((state >> (L-1-t)) & 1)==0
        words = (words << 2) | ((state >> (width-1)) << 1) | (state & 1)
        state = evolve(state,width)
    assert np.all(candidate==candidate[:,:1])
    favourable = words[candidate[:,0]]
    assert len(favourable) == len(rows) >> L
    assert np.all(favourable[:,1:]==favourable[:,1:2])
    # In the binary code for the final pair, site 0 is the low bit.
    assert np.all((favourable[:,0] ^ favourable[:,1])==1)
    print(L,len(rows),len(favourable),1<<L,sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=10,choices=range(2,11))
    args = parser.parse_args()
    print("L\tassignments_of_other_bits\tfavourable\tprobability_denominator")
    for L in range(2,args.last+1):
        corner(L)

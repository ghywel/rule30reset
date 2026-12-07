"""Independent adjacent-decoder replay, with west as the high-order bit."""
import csv
import gzip
from pathlib import Path

import numpy as np


def counts(memory):
    cones = 1 << (2*memory+1)
    masses = np.zeros(2 << (2*memory), dtype=np.uint32)
    for lo in range(0, cones, 1 << 17):
        row = np.arange(lo, min(cones, lo+(1 << 17)), dtype=np.uint32)
        code = np.zeros_like(row)
        for _ in range(memory):
            code = (code << 2) | ((row >> memory) & 3)
            row = (row >> 1) ^ (row | (row << 1))
        label = 2*code + ((row >> memory) & 1)
        np.add.at(masses, label, 1)
    return masses.reshape(-1,2)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    with (here/"predictive-adjacent-results.csv").open() as f:
        for entry in csv.DictReader(f):
            m = int(entry["memory"])
            mass = counts(m)
            zero,one = mass.T
            total = zero+one
            assert int(total.sum()) == int(entry["cones"])
            assert int(np.maximum(zero,one).sum()) == int(entry["correct"])
            assert np.count_nonzero(total) == int(entry["seen"])
            assert np.count_nonzero(total == 0) == int(entry["unseen"])
            assert np.count_nonzero((total != 0) & (zero == one)) == int(entry["tied_seen"])
            table = np.select([total==0, zero>one, one>zero],[0,1,2],default=3).astype(np.uint8)
            if m == 5:
                assert table.tobytes() == (here/"predictive-adjacent-table.bin").read_bytes()
            if m == 11:
                out = here/"predictive-adjacent-table11.bin.gz"
                out.write_bytes(gzip.compress(table.tobytes(),mtime=0))
    print("All 11 widths, optimal counts and the smallest passing table agree.")

"""Fair Rule 30 at light-speed separations. Four binary forecasts, two independent panels."""
import argparse
import csv
import math
import random
from pathlib import Path


# Rows in each tier have nonoverlapping initial cones even at the largest delay.
TIERS = ((1, 32, 20), (33, 128, 17), (129, 512, 14),
         (513, 2048, 11), (2049, 4096, 10))
BASE_SEED = 0x20261207_4C495445
NAMES = ("colour_colour", "colour_change", "change_colour", "change_change")


def jump(row):
    return row ^ ((row >> 1) | (row >> 2))


def panel(first, last, log_count, seed):
    n = 1 << log_count
    width = 2 * (last + 1) + 1
    origins = 1
    for j in range(log_count):
        origins |= origins << (width << j)
    initial = random.Random(seed).getrandbits(width * n)
    row = jump(initial)
    source = row & origins
    source_change = source ^ ((initial >> 1) & origins)
    records = {}
    for d in range(1, last + 1):
        parent = row
        row = jump(parent)
        if d < first:
            continue
        target = row & origins
        target_change = target ^ ((parent >> 1) & origins)
        records[d] = [n-(x ^ y).bit_count() for x in (source, source_change)
                      for y in (target, target_change)]
    return records


def run(dest):
    with dest.open("w", newline="", encoding="utf-8") as output:
        w = csv.writer(output, lineterminator="\n")
        w.writerow(("gap", "source_target", "n_per_panel", "discovery_matches",
                    "confirmation_matches", "direction", "hoeffding", "allocated_alpha", "passes"))
        for first, last, log_count in TIERS:
            print(f"gaps {first}..{last}, n={1 << log_count} per independent panel", flush=True)
            train = panel(first,last,log_count,BASE_SEED+2*first)
            test = panel(first,last,log_count,BASE_SEED+2*first+1)
            n = 1 << log_count
            for d in range(first, last+1):
                for k, name in enumerate(NAMES):
                    a,b = train[d][k],test[d][k]
                    sign = 1 if 2*a >= n else -1
                    delta = max(0.0,sign*(b/n-.5))
                    p = math.exp(-2*n*delta**2)
                    alpha = .05/(len(NAMES)*d*(d+1))
                    w.writerow((d,name,n,a,b,sign,f"{p:.12g}",f"{alpha:.12g}",int(p<=alpha)))


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("output",type=Path)
    run(arg.parse_args().output)

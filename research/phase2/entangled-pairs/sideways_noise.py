"""Measure input-observation errors in exact east-to-west Rule 30 reconstruction."""
import csv
from pathlib import Path
import random
from statistics import mean, median
import sys


START = 2048
SAMPLES = 16384
MAX_DEPTH = 1024
REPEATS = 24
SEED = 157
CHECKPOINTS = (0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)
CONTROL_TIMES = (0, 1, 19, 101, 900, 5009, 16383)


def inputs():
    """Ordinary singleton evolution independent of the sideways recurrence."""
    width = SAMPLES + MAX_DEPTH
    origin = START + width + 2
    row = 1 << origin
    centre = east = 0
    control = {}
    for time in range(START + width):
        if time >= START:
            age = time - START
            centre |= ((row >> origin) & 1) << age
            east |= ((row >> (origin + 1)) & 1) << age
            if age in CONTROL_TIMES:
                control[age] = {
                    d: (row >> (origin - d)) & 1 for d in CHECKPOINTS
                }
        row = (row << 1) ^ (row | (row >> 1))
    return centre, east, control


def westward(centre, east):
    """The low SAMPLES bits are inside the cone at every tested depth."""
    yield centre
    for _ in range(MAX_DEPTH):
        centre, east = (centre >> 1) ^ (centre | east), centre
        yield centre


def flips(rng, bits):
    """A one with probability 2**(-bits) at each input age."""
    width = SAMPLES + MAX_DEPTH
    mask = (1 << width) - 1
    for _ in range(bits):
        mask &= rng.getrandbits(width)
    return mask


def match_rates(centre, east, clean, rng):
    mask = (1 << SAMPLES) - 1
    for power in (8, 6, 4):
        measures = [[] for _ in clean]
        for _ in range(REPEATS):
            noisy_centre = centre ^ flips(rng, power)
            noisy_east = east ^ flips(rng, power)
            for d, (reference, observed) in enumerate(zip(clean, westward(noisy_centre, noisy_east))):
                measures[d].append(((reference ^ observed) & mask).bit_count() / SAMPLES)
        for d, values in enumerate(measures):
            yield (f"1/{2**power}", d, mean(values), min(values), max(values))


def impulse(centre, east, clean):
    """Single changed centre sample, far from either edge of the sample."""
    locations = [2048 + i * 557 for i in range(24)]
    sizes = [[] for _ in CHECKPOINTS]
    for age in locations:
        for d, noisy in enumerate(westward(centre ^ (1 << age), east)):
            delta = (clean[d] ^ noisy) & ((1 << SAMPLES) - 1)
            assert ((delta >> (age - d)) & 1) == 1
            assert delta >> (age + 1) == 0
            assert delta & ((1 << (age - d)) - 1) == 0
            if d in CHECKPOINTS:
                sizes[CHECKPOINTS.index(d)].append(delta.bit_count())
    for depth, values in zip(CHECKPOINTS, sizes):
        yield depth, median(values), min(values), max(values)


def main(output):
    centre, east, control = inputs()
    clean = list(westward(centre, east))
    for age, expected in control.items():
        for depth, bit in expected.items():
            assert (clean[depth] >> age) & 1 == bit, (age, depth)
    with (output / "sideways-noise.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(("input_flip_probability", "depth", "mean_error", "min_error", "max_error"))
        writer.writerows(match_rates(centre, east, clean, random.Random(SEED)))
    with (output / "sideways-impulse.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(("depth", "median_wrong_bits", "min_wrong_bits", "max_wrong_bits"))
        writer.writerows(impulse(centre, east, clean))


if __name__ == "__main__":
    main(Path(sys.argv[1]))

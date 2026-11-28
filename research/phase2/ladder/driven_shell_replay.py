"""First failed even check on the listed extensions of the physical 20-bit cycle."""

import argparse
from pathlib import Path


def edge10(x):
    for _ in range(10):
        x = (x >> 2) ^ ((x >> 1) | x)
    return x


def physical(x):
    return (x >> 1) ^ (x | (x << 1))


def pinned_prefixes(width):
    choices = [0]
    for i in range(width):
        options = [x | bit << i for x in choices for bit in (0, 1)]
        if i % 2 == 0:
            choices = []
            for x in options:
                y = x
                for _ in range(i):
                    y = physical(y)
                if y & 1:
                    choices.append(x)
        else:
            choices = options
    return choices


def census(bands, leading, inner):
    starts = pinned_prefixes(inner)
    width = leading + inner
    worst = -1
    last_seed = None
    post_support = 0
    for u in bands:
        for x in starts:
            seed = (u << inner) | x
            y = seed
            for t in range(0, 2 * width + 1, 2):
                if y % 2 == 0:
                    if t == 0 or t < inner:
                        raise AssertionError("precomputed prefix lost a check")
                    post_support += t >= width
                    if t > worst:
                        worst, last_seed = t, seed
                    break
                y = physical(physical(y))
            else:
                raise ValueError(f"survives beyond {2 * width}: {seed}")
    print(width, leading, len(bands), len(starts), len(bands) * len(starts),
          post_support, worst, last_seed, flush=True)


def run(rounds, inner, save_bands):
    current = {820683, 822904, 911005, 912610}
    print("width leading bands prefixes starts after_support last_tick witness", flush=True)
    for stage in range(rounds + 1):
        depth = 20 + 10*stage
        for width in inner:
            census(current, depth, width)
        if stage < rounds:
            current = {edge10((u << 10) | x) for u in current for x in range(1024)}
    if save_bands:
        save_bands.write_text("".join(f"{u:x}\n" for u in sorted(current)), encoding="ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int)
    parser.add_argument("inner", type=int, nargs="+")
    parser.add_argument("--save-bands", type=Path)
    args = parser.parse_args()
    run(args.rounds, args.inner, args.save_bands)

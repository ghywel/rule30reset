"""Widen an avoidance strip using the two overlapping projections of a recurrent word.

An infinite path in a finite graph eventually stays in one cyclic component.
If that component forces a periodic masked pair, a finite-left Rule 30 history
cannot stay there (masked Jen). Apply this separately to both projections of
a wider physical history before joining their possible recurrent row words.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from triangle_avoidance import classes_for, heights, masked_rigid, scc, step


def filter_components(words, width):
    words = sorted(words)
    index = {word: i for i, word in enumerate(words)}
    succ = []
    for row in words:
        following = {step(width, left, right, row) for left in (0, 1) for right in (0, 1)}
        succ.append([index[w] for w in sorted(following) if w in index])
    component, count = scc(succ)
    _, members = heights(succ, component, count)
    cycles = classes_for(succ, component, count, members, width, need_rigid=False)
    keep = set()
    sizes = []
    for period, levels, _ in cycles.values():
        physical_levels = {words[i]: level for i, level in levels.items()}
        if masked_rigid(physical_levels, period, width) is None:
            sizes.append(len(levels))
            keep.update(physical_levels)
    return keep, sorted(sizes, reverse=True)


def widen(base, end):
    words = set(range(1, 1 << base))
    for width in range(base, end + 1):
        keep, sizes = filter_components(words, width)
        print(f"base={base} width={width} candidates={len(words)} "
              f"unresolved={len(keep)} component_sizes={sizes}", flush=True)
        if not keep:
            return
        words = {2*w + bit for w in keep for bit in (0, 1)
                 if ((2*w + bit) % (1 << width)) in keep}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("last_width", type=int)
    args = parser.parse_args()
    widen(args.base, args.last_width)

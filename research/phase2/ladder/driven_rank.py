"""Largest image until all two-driver branches fit under a chosen threshold."""

import argparse


def maps(width):
    size = 1 << width
    return [
        tuple(((x >> 2) ^ ((x >> 1) | x)) % size
              for x in range(driver * size, (driver + 1) * size))
        for driver in range(4)
    ]


def maximal(sets):
    kept = []
    for candidate in sorted(sets, key=len, reverse=True):
        if not any(candidate <= larger for larger in kept):
            kept.append(candidate)
    return kept


def classify(width, threshold):
    size = 1 << width
    tables = maps(width)
    current = [frozenset(range(size))]
    print("tick maximum_rank maximal_sets_above_threshold", flush=True)
    tick = 0
    while current:
        print(tick, max(map(len, current)), len(current), flush=True)
        images = {frozenset(table[x] for x in source)
                  for table in tables for source in current}
        tick += 1
        following = maximal(s for s in images if len(s) > threshold)
        if set(following) == set(current):
            print("fixed family above threshold at tick", tick, flush=True)
            return
        current = following
        if not current:
            print(tick, f"at most {threshold}", 0, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("threshold", type=int)
    args = parser.parse_args()
    classify(args.width, args.threshold)

"""Regenerate the rank pages in FourColumnForks.lean from the 1001 safety game.

Use --check to compare the computed table with the checked-in Lean source.
With no argument, write the Lean page declaration to stdout.
"""
import argparse
from pathlib import Path

WIDTH = 13
SIZE = 1 << WIDTH


def successors(row, east):
    """The two western inputs toggle only bit zero of the next row."""
    zero = ((row << 1) ^ (row | (row >> 1) | (east << (WIDTH - 1)))) % SIZE
    return tuple(s for s in (zero, zero ^ 1) if not (row & s & 9) and (row | s) & 6 == 6)


def fork_ranks():
    graph = [(successors(r, 0), successors(r, 1)) for r in range(SIZE)]
    region = set(range(SIZE))
    while True:
        rank = {}
        depth = 1
        while True:
            new = {
                r for r in region if r not in rank
                and all(
                    (len(choices) == 2 and all(s in region for s in choices))
                    or any(s in rank for s in choices)
                    for choices in graph[r]
                )
            }
            if not new:
                break
            rank.update(dict.fromkeys(new, depth))
            depth += 1
        if len(rank) == len(region):
            return rank
        region = set(rank)


def pages(rank):
    data = bytes(rank.get(r, 0) for r in range(SIZE))
    lines = ["private def page : Nat → Nat"]
    for offset in range(0, SIZE, 256):
        word = int.from_bytes(data[offset:offset + 256], "little")
        lines.append(f"  | {offset // 256} => {word:#x}")
    return "\n".join([*lines, "  | _ => 0", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rank = fork_ranks()
    data = pages(rank)
    if args.check:
        source = Path(__file__).with_name("FourColumnForks.lean").read_text()
        assert source.count(data) == 1, "rank pages differ from the Lean source"
        assert all(14 + 32 * j in rank for j in range(256))
        print(f"{len(rank)} winning rows, maximum rank {max(rank.values())}, all 256 tails at prefix 14")
    else:
        print(data, end="")

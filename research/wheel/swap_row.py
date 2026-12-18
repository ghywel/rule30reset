"""Turn the eastern witness into a finite full row. Run with the deadline JSON."""
import json
from pathlib import Path
import sys


def full_row(receipt):
    example = receipt["longest"]
    assert example["n"] == 83 and example["prefix"] == "10"
    # The two 11-gap choices, beginning with white at tick zero.
    tape = "".join("0" + "1" * (2 * int(g) - 1)
                   for g in "53355553555" + "35355553555")
    assert len(tape) == 196
    # Invert columns at fixed time. The zero centre in this recurrence may
    # alternate because the left neighbour is black at every odd tick.
    left = []
    boundary = [0] * len(tape)
    current = list(map(int, tape))
    while current:
        left.append(current[0])
        child = [current[t+1] ^ (b | c) for t, (b, c)
                 in enumerate(zip(current[:-1], boundary))]
        boundary, current = current, child

    # No imposed boundary now. Run the literal eight-entry rule from one row.
    seed = left[::-1] + [0] + list(map(int, example["east"]))
    row = seed[:]
    centre, west, east = "", "", ""
    for t in range(168):
        pos = len(left) - t
        centre += str(row[pos])
        west += str(row[pos-1])
        if t % 2 == 0:
            east += str(row[pos+1])
        row = [int("01111000"[4*a + 2*b + c])
               for a, b, c in zip(row, row[1:], row[2:])]
    assert west == tape[:168]
    assert east[:83] == example["samples"]
    assert east == "".join(str(1-int(b)) for b in tape[:166:2]) + "0"
    assert centre == "01" * 83 + "00"
    print("west (-1 first)", "".join(map(str, left)))
    print("centre ticks 0..167", centre)
    print("sample 83 at tick 166, west/centre/east", west[166], centre[166], east[83])


if __name__ == "__main__":
    full_row(json.loads(Path(sys.argv[1]).read_text()))

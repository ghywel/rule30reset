"""Finite strips with two neighbouring columns forbidden to repeat black.

Bit zero is west. Both exterior inputs are chosen afresh at every tick.
Use the S34 SCC implementation and report the first returns (up to 12) of
the eastern constrained site inside components passing two necessary tests.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import classes_for, heights, scc, step


def test(width, pair):
    mask = 3 << pair
    children = []
    for row in range(1 << width):
        outputs = {step(width, west, east, row) for west in (0, 1) for east in (0, 1)}
        children.append(sorted(dest for dest in outputs if not row & dest & mask))
    comp, count = scc(children)
    _, members = heights(children, comp, count)
    classes = classes_for(children, comp, count, members, width)
    active = 1 << (pair + 1)
    live = []
    gaps = set()
    for group, (period, levels, rigid) in classes.items():
        if rigid is not None:
            continue
        horizontal = 0
        for row in levels:
            horizontal |= row & (row >> 1)
        if horizontal != (1 << (width-1))-1:
            continue
        live.append(len(levels))
        pulse = {row for row in levels if row & active}
        frontier = pulse
        for gap in range(1, 13):
            reached = {dst for row in frontier for dst in children[row] if comp[dst] == group}
            if reached & pulse:
                gaps.add(gap)
            frontier = reached - pulse
    return len(classes), sorted(live, reverse=True), sorted(gaps)


if __name__ == "__main__":
    for width in range(2, 16):
        starts = range(width-1) if width == 12 else [(width-2)//2]
        for pair in starts:
            print(width, pair, *test(width, pair), flush=True)

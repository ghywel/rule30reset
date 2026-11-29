"""Give each white-repeat test extra physically evolved, unrestricted columns."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import classes_for, heights, scc, step


def screen(band, west, east):
    width = west + band + east
    mask = ((1 << band) - 1) << west
    edges = []
    for row in range(1 << width):
        outputs = {step(width, a, b, row) for a in (0, 1) for b in (0, 1)}
        edges.append(sorted(after for after in outputs if (row | after) & mask == mask))
    groups, count = scc(edges)
    _, members = heights(edges, groups, count)
    recurrent = classes_for(edges, groups, count, members, width)
    live = []
    rigid = []
    for _, (period, rows, fixed) in recurrent.items():
        if fixed is not None:
            rigid.append((period, fixed[0]))
            continue
        horizontal = 0
        for row in rows:
            horizontal |= row & (row >> 1)
        if horizontal == (1 << (width - 1)) - 1:
            live.append(len(rows))
    return len(recurrent), rigid, sorted(live, reverse=True)


if __name__ == "__main__":
    for band in (3, 2, 1):
        for extra in range(9):
            for west in range(extra + 1):
                east = extra - west
                print(band, west, east, *screen(band, west, east), flush=True)

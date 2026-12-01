"""Find fixed periodic pairs on recurrent Rule 30 strips avoiding a horizontal all-white base.

Bit 0 is the west end. The two exterior bits can vary at every step. A pair
may depend on the recurrent component. A masked pair reads (a, a or b).
The output reports component sizes without such a rigid pair on cyclic levels.
"""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "modulus-two"))
from claudeM5_two_certs import classes_for, heights, scc, step


def allowed(row, width, length):
    mask = (1 << length) - 1
    return all((row >> i) & mask for i in range(width - length + 1))


def masked_rigid(levels, period, width):
    for j in range(width - 1):
        readings = {}
        for row, level in levels.items():
            phase = level % period
            pair = (row >> j) & 3
            masked = 1 if pair & 1 else pair
            if readings.setdefault(phase, masked) != masked:
                break
        else:
            return j
    return None


def literal_step(row, width, west, east):
    bits = [west] + [(row >> j) & 1 for j in range(width)] + [east]
    return sum((bits[j] ^ (bits[j+1] | bits[j+2])) << j for j in range(width))


def run(width, length):
    size = 1 << width
    permitted = [allowed(r, width, length) for r in range(size)]
    succ = [[] for _ in range(size)]
    for row, ok in enumerate(permitted):
        if ok:
            for west in (0, 1):
                for east in (0, 1):
                    dst = step(width, west, east, row)
                    if width <= 6:
                        assert literal_step(row, width, west, east) == dst
                    if permitted[dst] and dst not in succ[row]:
                        succ[row].append(dst)
    # Each phase of the spatial checkerboard is a fixed point.
    for offset in (0, 1):
        row = sum(((j+offset) % 2) << j for j in range(width))
        assert row in succ[row]
    # On the four-ring, 1000 becomes 1101, then 0001 (spatial drift). Its free-strip factors survive
    # the length-five ban, and the long-strip frame 1000 fails the length-three ban.
    for word, nxt in (([1,0,0,0], [1,1,0,1]), ([1,1,0,1], [0,0,0,1])):
        row = sum(word[j % 4] << j for j in range(width))
        other = sum(nxt[j % 4] << j for j in range(width))
        assert step(width, word[-1], word[width % 4], row) == other
        if length >= 4:
            assert other in succ[row]
    comp, nc = scc(succ)
    _, members = heights(succ, comp, nc)
    cycles = classes_for(succ, comp, nc, members, width)
    bad_pair = []
    bad_mask = []
    for period, levels, pair in cycles.values():
        if pair is None:
            bad_pair.append(len(levels))
            if masked_rigid(levels, period, width) is None:
                bad_mask.append(len(levels))
    return dict(width=width, base=length, valid=sum(permitted),
                recurrent=len(cycles), unpinned=len(bad_pair),
                unpinned_mask=len(bad_mask), largest_unpinned=max(bad_mask, default=0),
                max_period=max(period for period, _, _ in cycles.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=16)
    args = parser.parse_args()
    for length in (2, 3, 5, 7):
        for width in range(max(3, length), args.max_width+1):
            result = run(width, length)
            print(json.dumps(result), flush=True)
            if result["unpinned_mask"] == 0:
                break

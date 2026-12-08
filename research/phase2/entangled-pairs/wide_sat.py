"""SAT on a wide observed strip, with temporal reconstruction as redundant propagation."""
import argparse
from pathlib import Path
from white_ticks import bit, clauses, step


def dense_window(gap, last_search, length):
    last = last_search + length
    physical_offset = last + 2
    mask = (1 << (gap + 1)) - 1
    row = 1 << physical_offset
    rows = []
    prefix = [0]
    for _ in range(last+1):
        strip = (row >> (physical_offset - gap)) & mask
        rows.append(strip)
        prefix.append(prefix[-1] + bit(strip, gap))
        row = step(row)
    # First gap-1 centre samples fix that many -1 samples whenever black.
    # Break ties with the total number of black constraints over the full scan.
    def score(first):
        return (prefix[first + gap - 1] - prefix[first],
                prefix[first + length] - prefix[first])
    first = max(range(last_search + 1), key=score)
    return first, score(first), gap, rows


def write_cnf(gap, first, last, offset, rows, path):
    width = gap + 1
    def idx(t, x):
        return (t - first) * width + x + gap + 1
    base = list(clauses(gap, first, last, offset, rows))
    # Left permutivity lets the solver work from the temporal -1 column
    # towards time-zero cell values. These reuse variables of the original
    # gate clauses, so use the variables in that order in the DIMACS file.
    temporal = [idx(t, -1) for t in range(first, first + gap - 1)
                if not bit(rows[t], offset)]
    priority = temporal + [idx(last, x) for x in range(1 - gap, 0)]
    names = dict.fromkeys(priority + list(range(1, idx(last, 0) + 1)))
    names.update((var, new) for new, var in enumerate(names, 1))
    # Redundant backward clauses use a six-clause mux decomposition of
    # left = out xor (centre or right) with the already-available bit out.
    # The full truth-table clauses remain in the input.
    for t in range(first, first + gap - 1):
        for x in range(-gap + 2, -1):
            l, c, r, n = idx(t, x-1), idx(t, x), idx(t, x+1), idx(t+1, x)
            base.extend([[-c, n, l], [-c, -n, -l], [-r, n, l], [-r, -n, -l],
                         [c, r, -n, l], [c, r, n, -l]])
    diff = [-idx(last, x) if bit(rows[last], offset + x) else idx(last, x)
            for x in range(1 - gap, 0)]
    identity = (rows[last] >> (offset-gap+1)) & ((1 << (gap-1))-1)
    # Save the full list of input pinned rows independently of the DIMACS ordering.
    path.with_suffix(".strip.txt").write_text(f"{gap} {first} {last} {identity:x}\n", encoding="ascii")
    with path.open("w", encoding="ascii", newline="\n") as f:
        f.write(f"p cnf {len(names)} {len(base) + 1}\n")
        for clause in base + [diff]:
            f.write(" ".join(str(names[abs(v)] if v > 0 else -names[abs(v)]) for v in clause) + " 0\n")
    print(f"gap {gap} window {first}..{last} free temporal inputs {len(temporal)} actual {identity:x}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("gap", type=int)
    p.add_argument("last_search", type=int)
    p.add_argument("length", type=int)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    first, scores, offset, rows = dense_window(a.gap, a.last_search, a.length)
    print("black constraints", scores)
    write_cnf(a.gap, first, first+a.length, offset, rows, a.output)

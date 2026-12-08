"""Exact causal tests for the singleton pair. Uses python-sat only for `strip`."""
import argparse
from itertools import product
from collections import Counter


def step(row):
    return (row << 1) ^ (row | (row >> 1))


def singleton(last):
    """Bit last+2 of each returned row is site zero."""
    offset = last + 2
    row = 1 << offset
    rows = []
    for _ in range(last + 1):
        rows.append(row)
        row = step(row)
    return offset, rows


def bit(row, index):
    return (row >> index) & 1


def sites(rows, offset, positions):
    return [[bit(row, offset + site) for site in positions] for row in rows]


def predict_east(centre, west):
    """All possible site +1 colours at the last tick from a local adjacent history."""
    length = len(centre)
    width = (1 << length) - 1
    rows = list(range(1 << length))
    for tick in range(length - 1):
        if centre[tick] == 0:
            exact = centre[tick + 1] ^ west[tick]
            rows = [row for row in rows if (row & 1) == exact]
        incoming = centre[tick]
        width >>= 1
        rows = list({(step(row) ^ incoming) & width for row in rows})
    return {row & 1 for row in rows}


def white(memory, last):
    offset, rows = singleton(last + 1)
    traced = sites(rows, offset, [-1, 0, 1])
    west, centre, east = zip(*traced)
    if memory > 13:
        raise ValueError("This routine explicitly enumerates every eastern word")
    counts = Counter()
    first = {}
    cache = {}
    for tick in range(max(336, 335 + memory), last + 1):
        if centre[tick]:
            continue
        start = tick - memory + 1
        key = centre[start:tick + 1], west[start:tick + 1]
        if key not in cache:
            cache[key] = predict_east(*key)
        allowed = cache[key]
        assert east[tick] in allowed
        local = centre[tick - 1] == 0 and west[tick - 1] == 1
        if local:
            assert allowed == {1}
        if len(allowed) == 1:
            assert (west[tick] ^ next(iter(allowed))) == centre[tick + 1]
        status = "two ticks" if local else "longer certificate" if len(allowed) == 1 else "open in window"
        first.setdefault(status, tick)
        counts[status] += 1
    print("memory", memory, "through", last, "white ticks", sum(counts.values()), flush=True)
    for status in counts:
        print(status, counts[status], "first", first[status], flush=True)


def eastern_first_hits(start, stop):
    offset, rows = singleton(stop)
    hits = {}
    for j in range(1, stop - start + 1):
        changed = rows[start] ^ (1 << (offset + j))
        for t in range(start + 1, stop + 1):
            changed = step(changed)
            if bit(changed ^ rows[t], offset):
                assert bit(rows[t - 1], offset) == 0
                hits.setdefault(t, j)
                break
    print("eastern first hits", start, stop, "distinct target ages", len(hits), flush=True)
    for t, j in sorted(hits.items()):
        if t > 336:
            print(t - 1, t, j, bit(rows[t], offset), flush=True)


def clauses(gap, first, last, offset, rows):
    """An exact driven strip. White centre transitions impose no west constraint."""
    width = gap + 1
    def var(t, site):
        return (t - first) * width + (site + gap) + 1
    forbidden = [(l, c, r, 1 - (l ^ (c | r))) for l, c, r in product((0, 1), repeat=3)]
    def pin(t, site, value):
        v = var(t, site)
        return [v if value else -v]
    for t in range(first, last + 1):
        yield pin(t, -gap, bit(rows[t], offset - gap))
        yield pin(t, 0, bit(rows[t], offset))
        if t == last:
            break
        if bit(rows[t], offset):
            yield pin(t, -1, 1 - bit(rows[t + 1], offset))
        for j in range(1 - gap, 0):
            ids = (var(t, j - 1), var(t, j), var(t, j + 1), var(t + 1, j))
            yield from ([-v if value else v for v, value in zip(ids, values)] for values in forbidden)


def strip(gap, first, last, cnf, solver_name):
    from pysat.solvers import Solver
    offset, rows = singleton(last)
    formula = list(clauses(gap, first, last, offset, rows))
    base = (last - first) * (gap + 1)
    neg = [-(base + j + 1) if bit(rows[last], offset - gap + j) else base + j + 1 for j in range(1, gap)]
    if cnf:
        with open(cnf, "w", encoding="ascii", newline="\n") as f:
            f.write(f"p cnf {base + gap + 1} {len(formula) + 1}\n")
            for clause in formula + [neg]:
                f.write(" ".join(map(str, clause)) + " 0\n")
    print("strip", gap, first, last, "checking", len(formula) + 1, "clauses", flush=True)
    with Solver(name=solver_name, bootstrap_with=formula + [neg]) as solver:
        if not solver.solve():
            actual = (rows[last] >> (offset - gap + 1)) & ((1 << (gap - 1)) - 1)
            print("UNSAT", hex(actual), flush=True)
            return
        model = solver.get_model()
        values = [v > 0 for v in model]
        assert all(any(values[abs(v)-1] == (v > 0) for v in clause) for clause in formula + [neg])
        ambiguous = [j for j in range(1-gap, 0)
                     if values[base+j+gap] != bool(bit(rows[last], offset+j))]
        print("SAT alternate in driven strip", ambiguous, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    w = modes.add_parser("white")
    w.add_argument("memory", type=int)
    w.add_argument("last", type=int)
    h = modes.add_parser("hits")
    h.add_argument("start", type=int)
    h.add_argument("stop", type=int)
    s = modes.add_parser("strip")
    for name in ("gap", "first", "last"):
        s.add_argument(name, type=int)
    s.add_argument("--cnf")
    s.add_argument("--solver", default="cd19")
    a = parser.parse_args()
    if a.mode == "white":
        white(a.memory, a.last)
    elif a.mode == "hits":
        eastern_first_hits(a.start, a.stop)
    else:
        strip(a.gap, a.first, a.last, a.cnf, a.solver)

"""Exact physical prefix test for the kit's 98-tick swap blocks.

Run with a fresh output directory. Use the existing Rule 30 cone and two LRAT
checkers. The first sample has a white centre. No trap or seed is assumed.
"""
import argparse
from pathlib import Path
import json

from audit_gap_observers import Cone, digest, read_row, sample_bits, solve

TAIL = "355553555"
BLOCKS = ("35" + TAIL, "53" + TAIL)
LIMIT = 133


def demands(n):
    # Each word includes its closing kick. Adjacent blocks share that sample.
    a, b = (sample_bits(w)[:-1] for w in BLOCKS)
    assert len(a) == len(b) == 49
    assert [j for j in range(49) if a[j] != b[j]] == [3, 5]
    return [(a[i % 49], b[i % 49]) for i in range(n)]


def cone_cnf(n):
    cone = Cone(n)
    for i, (a, b) in enumerate(demands(n)):
        v = cone.gate(i)
        if a == b:
            cone.clauses.append([v if a == "1" else -v])
        elif i % 49 == 5:
            # The bit at sample 3 freely selects the block. Sample 5 is its complement.
            u = cone.gate(i - 2)
            cone.clauses.extend([[v, u], [-v, -u]])
    header = f"p cnf {cone.nv} {len(cone.clauses)}\n"
    return (header + "".join(" ".join(map(str, c)) + " 0\n" for c in cone.clauses)).encode()


def replay(n, model):
    row = "".join("1" if i in model else "0" for i in range(1, 17 + 2 * (n - 1)))
    # Independent literal truth table, numbered 000 to 111, with a shrinking east edge.
    cells = list(map(int, row))
    bits = ""
    for tick in range(2 * n - 1):
        if tick % 2 == 0:
            bits += str(cells[0])
        parent = [tick % 2] + cells
        cells = [(30 >> (4 * a + 2 * b + c)) & 1
                 for a, b, c in zip(parent, parent[1:], parent[2:])]
    read_row(row, bits)
    # Check gap spacings directly, with all unobserved suffix choices left open.
    choices = []
    for i in range(0, n, 49):
        part = bits[i:i+49]
        matches = []
        for choice, word in enumerate(BLOCKS):
            kicks = {0}
            t = 0
            for gap in word:
                t += int(gap)
                kicks.add(t)
            if all((b == "1") == (j in kicks) for j, b in enumerate(part)):
                matches.append(str(choice))
        if not matches:
            raise ValueError("Model disagrees with both block choices")
        choices.append(matches[0] if len(matches) == 1 else "?")
    return dict(prefix="".join(choices), samples=bits, east=row)


def main(args):
    args.output.mkdir(parents=True, exist_ok=True)
    results = {}

    def test(n):
        if n not in results:
            body = cone_cnf(n)
            model, proof = solve(args, args.output, str(n), body)
            result = replay(n, model) if model is not None else proof
            result.update(n=n, sat=model is not None, cnf=digest(body))
            results[n] = result
            print(n, "replayed" if model is not None else "refused, LRAT twice", flush=True)
        return results[n]["sat"]

    # Every prefix of an attainable word is attainable by the same row.
    low, high = 1, LIMIT
    if not test(low) or test(high):
        raise ValueError("The positive control or the proposed exclusion failed")
    while high - low > 1:
        mid = (high + low) // 2
        if test(mid):
            low = mid
        else:
            high = mid
    receipt = dict(longest=results[low], first_impossible=results[high])
    (args.output / "deadline.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cadical", default="cadical")
    parser.add_argument("--cake", default="cake_lpr")
    parser.add_argument("--lrat", default="lrat-check")
    main(parser.parse_args())

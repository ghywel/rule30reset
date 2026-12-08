"""Check every SAT fibre against direct Rule 30 evolution at L = 7, 8, 9.

Requires python-sat. Run from any working directory with python review_forced.py.
"""
import csv
from pathlib import Path

from pysat.solvers import Solver

from forced_sat import build


def direct_fibres(horizon):
    """Index all eastern completions by the observed pair word, in physical coordinates."""
    width = 2 * horizon + 2
    mask = (1 << width) - 1
    fibres = {}
    for seed in range(1 << width):
        row = seed
        word = 0
        for tick in range(horizon + 1):
            # Index 0 is site -L-1. Through tick L the observations are inside its cone.
            west = (row >> horizon) & 1
            centre = (row >> (horizon + 1)) & 1
            word = (word << 2) | (west << 1) | centre
            if tick < horizon:
                row = ((row << 1) ^ (row | (row >> 1))) & mask
        east = seed >> (horizon + 2)
        bit = 1 << east
        previous = fibres.get(word, 0)
        assert not (previous & bit), "a pair word and east must determine the western seed"
        fibres[word] = previous | bit
    return fibres


def sat_easts(horizon, word):
    pairs = [(word >> (2 * (horizon - tick))) & 3 for tick in range(horizon + 1)]
    western = [pair >> 1 for pair in pairs]
    centre = [pair & 1 for pair in pairs]
    variables, clauses = build(horizon, western, centre)
    inputs = [variables[0, j] for j in range(1, horizon + 1)]
    with Solver(name="cd19", bootstrap_with=clauses) as solver:
        while solver.solve():
            model = set(solver.get_model())
            east = sum(1 << k for k, var in enumerate(inputs) if var in model)
            yield east
            # Block the eastern seed alone, regardless of any auxiliary variables.
            solver.add_clause([-var if var in model else var for var in inputs])


def verify(horizon, reference):
    fibres = direct_fibres(horizon)
    cones = forced = 0
    for word, direct in fibres.items():
        easts = list(sat_easts(horizon, word))
        recovered = 0
        for east in easts:
            assert not (recovered & (1 << east))
            recovered |= 1 << east
        assert recovered == direct, (horizon, word)
        cones += len(easts)
        for k in range(horizon):
            mask = (1 << (k + 1)) - 1
            prefixes = {east & mask for east in easts}
            forced += sum(((east & mask) ^ (1 << k)) not in prefixes for east in easts)
    assert cones == int(reference["cones"]) == 1 << (2 * horizon + 2)
    assert forced == int(reference["forced_tally"])
    print(horizon, len(fibres), cones, forced, f"{forced/cones:.12f}", flush=True)


if __name__ == "__main__":
    table = Path(__file__).resolve().parents[1] / "intel" / "east-bits.tsv"
    with table.open(encoding="utf-8", newline="") as source:
        rows = {int(row["L"]): row for row in csv.DictReader(source, delimiter="\t")}
    print("L words cones forced mean", flush=True)
    for horizon in (7, 8, 9):
        verify(horizon, rows[horizon])

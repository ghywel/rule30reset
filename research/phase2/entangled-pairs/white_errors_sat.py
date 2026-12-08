"""Ask whether any of the frozen white errors are impossible given a longer past."""
import argparse
import sys
from pathlib import Path

from pysat.solvers import Solver
from strip_singleton_replay import AGES, WARM, model, windows

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pair-rate" / "k136"))
from forced_sat import build


def test(memory):
    learned = model()
    for age, rows in windows().items():
        misses = certified = 0
        repairs = []
        for t in range(WARM, len(rows) - 1):
            east = rows[t] >> 16
            if east:
                continue
            code, guess = 0, 0
            for k in range(1, 9):
                adjacent = rows[t + 1 - k] >> 15
                w, c = adjacent & 1, adjacent >> 1
                code |= (2 * w + c) << (2 * (k - 1))
                n0, n1 = learned[k, code]
                if n0 + n1 >= 16:
                    guess = int(n1 > n0)
            if guess == rows[t + 1] >> 16:
                continue
            misses += 1
            history = rows[t + 1 - memory:t + 1]
            west = [(r >> 15) & 1 for r in history]
            centre = [r >> 16 for r in history]
            _, formula = build(memory, west, centre + [guess])
            with Solver(name="cd19", bootstrap_with=formula) as solver:
                if not solver.solve():
                    certified += 1
                    repairs.append(age + t + 1)
        assert misses == {AGES[0]: 596, AGES[1]: 605}[age]
        print(age, "memory", memory, "original errors", misses, "certified repairs", certified,
              "first target ages", repairs[:10], flush=True)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("memory", type=int, choices=range(8, WARM+1), metavar="8..512")
    test(a.parse_args().memory)

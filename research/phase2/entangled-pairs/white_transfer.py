"""Overlay exact short eastern certificates on the original frozen forecasts."""
from functools import lru_cache
import argparse
from white_ticks import predict_east
from strip_singleton_replay import AGES, WARM, model, rule, windows


def compare(memory):
    read_east = lru_cache(maxsize=None)(predict_east)
    learned = model()
    for age, rows in windows().items():
        strip = set(range(1 << 15))
        left, centre = [], []
        correct = certified = rescued = 0
        for tick, (row, nxt) in enumerate(zip(rows, rows[1:])):
            west, current, answer = row & 1, row >> 16, nxt >> 16
            candidates = {v >> 14 for v in strip}
            if len(candidates) == 1:
                left.append(next(iter(candidates)))
                centre.append(current)
                assert left[-1] == (row >> 15) & 1
            else:
                left.clear()
                centre.clear()
            if tick >= WARM:
                assert len(strip) == 1 and len(centre) >= max(memory, 8)
                if current:
                    forecast = 1 - left[-1]
                else:
                    forecast = 0
                    code = 0
                    for j in range(1, 9):
                        code |= (2 * left[-j] + centre[-j]) << (2 * (j - 1))
                        n0, n1 = learned[j, code]
                        if n0 + n1 >= 16:
                            forecast = int(n1 > n0)
                    allowed = read_east(tuple(centre[-memory:]), tuple(left[-memory:]))
                    if len(allowed) == 1:
                        certified += 1
                        assert left[-1] ^ next(iter(allowed)) == answer
                        rescued += forecast != answer
                correct += forecast == answer
            strip = {(rule(west | (v << 1) | (current << 16)) >> 1) & 32767
                     for v in strip if not (current and (v >> 14) == answer)}
        assert correct == {AGES[0]: 7596, AGES[1]: 7587}[age]
        print(age, "white calls certified", certified, "original", correct,
              "errors removed", rescued, "hybrid", correct + rescued)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("memory", type=int, choices=range(2, 14), metavar="2..13")
    compare(parser.parse_args().memory)

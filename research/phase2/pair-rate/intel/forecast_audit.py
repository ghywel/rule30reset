"""Reanalyse the saved K135 counts. No simulation or third-party package."""

import csv
from decimal import Decimal, ROUND_CEILING, localcontext
import math
from pathlib import Path
import re
import statistics


RESULTS = Path(__file__).resolve().parent.parent / "results"


def entropy(p):
    if p == 0:
        return 0.0
    return (-p * math.log(p) - (1 - p) * math.log1p(-p)) / math.log(2)


def binomial_lower_tail_upper(n, k, p):
    """Outward upper bound on the lower-tail probability at an exact decimal p."""
    with localcontext() as context:
        context.prec = 45
        context.rounding = ROUND_CEILING
        q = 1 - p  # Exact for the short input p used below.
        # Every multiplication is positive and rounded up. This also avoids
        # a transcendental power function and cancellation in the tail sum.
        term = Decimal(1)
        factor = q
        power = n
        while power:
            if power % 2:
                term *= factor
            factor *= factor
            power //= 2
        total = term
        for j in range(1, k + 1):
            term = term * (n - j + 1) * p / j / q
            total += term
        return total


def binomial_check():
    lines = (RESULTS / "plain384.txt").read_text().splitlines()
    n = int(re.search(r"pairs (\d+)", lines[0]).group(1))
    k = int(re.search(r"L\s+384\s+agreeing\s+(\d+)", "\n".join(lines)).group(1))
    p = Decimal("0.000000334")
    tail = binomial_lower_tail_upper(n, k, p)
    assert n == 20_000_000_000 and k == 6490 and tail < Decimal(".01")
    print(f"L=384: {k:,}/{n:,}; at S={p}, P(X <= {k}) <= {tail:.15f}")
    print(f"99% lower limit on collision bits (ideal iid trials): {-math.log2(p):.9f}")
    return -math.log2(p)


def minimum_error_floor(bits, profile):
    """Lower bound on error given entropy floor and bins of coarse uncertainties."""
    low, high = 0.0, 0.5
    for _ in range(60):
        level = (low + high) / 2
        achievable = sum(weight * entropy(min(level, cap)) for weight, cap in profile)
        if achievable < bits:
            low = level
        else:
            high = level
    return sum(weight * min(low, cap) for weight, cap in profile)


def finite_bounds(collision_bits):
    with (RESULTS / "levels26.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    g26 = sum(float(r["eta_next"]) for r in rows)
    increment = float(rows[-1]["eta_next"])
    denominator = 4**26
    bins = [int(rows[-1][f"h{j:02d}"]) for j in range(20)]
    assert sum(bins) == int(rows[-1]["umass"])
    profile = [(weight / denominator, (j + 1) / 40) for j, weight in enumerate(bins)]
    undecided = sum(bins) / denominator
    print(f"G(26)={g26:.12f}; eta(27)={increment:.12f}; U={undecided:.12f}")
    print("past  entropy_floor  Fano_error  undecided_error  binned_error")
    for m in (32, 50, 64, 80, 100, 128, 160, 175):
        # Upper round the two source numbers and lower round the collision bits.
        lower = (math.floor(1e8 * collision_bits) / 1e8
                 - math.ceil(1e8 * g26) / 1e8
                 - (m - 26) * math.ceil(1e8 * increment) / 1e8) / (384 - m)
        print(f"{m:4} {lower:.9f} {minimum_error_floor(lower, [(1, .5)]):.9f} "
              f"{minimum_error_floor(lower, [(undecided, .5)]):.9f} "
              f"{minimum_error_floor(lower, profile):.9f}")
    print("at hypothetical infinite entropy excess 0.038, binned error floor",
          f"{minimum_error_floor(.038, profile):.9f}")


def log_mean_probability(losses):
    best = min(losses)
    return best - math.log2(statistics.mean(2**(best - l) for l in losses))


def clone_window(prefix, population, a, b):
    with (RESULTS / f"{prefix}-deaths.tsv").open() as f:
        rows = csv.reader(f, delimiter="\t")
        counts = [0.0] * (len(next(rows)) - 1)
        for row in rows:
            t = int(row[0])
            if t == a:
                early = counts.copy()
            if t == b:
                break
            for i, v in enumerate(row[1:]):
                counts[i] -= math.log2(1 - int(v) / population)
    changes = [end - start for start, end in zip(early, counts)]
    factor = math.log(2) / (2 * (b - a))
    cloud = statistics.variance(changes) * factor
    endpoint = (statistics.variance(counts) - statistics.variance(early)) * factor
    raw = statistics.mean(changes) / (b - a)
    ratio = (log_mean_probability(counts) - log_mean_probability(early)) / (b - a)
    weights = [2**(min(counts) - value) for value in counts]
    ess = sum(weights)**2 / sum(w*w for w in weights)
    print(f"{population:6} {b:4} {raw:.7f} {cloud:.7f} {endpoint:.7f} {ratio:.7f} "
          f"{ess:.3f} {max(weights)/sum(weights):.1%}")


if __name__ == "__main__":
    finite_bounds(binomial_check())
    print("P      end  raw       windowVar endpointVar ratioMean  ESS end_max_share")
    for label, p, b in (("pop1000", 1000, 8192), ("pop4000", 4000, 8192),
                        ("agree", 16000, 8192), ("pop64000", 64000, 8192),
                        ("pop64000", 64000, 4096), ("pop256000", 256000, 4096)):
        clone_window(label, p, 1024, b)

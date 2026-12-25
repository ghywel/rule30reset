"""Exact finite checks for R427's moving cut formulas. No statistical tests."""
from itertools import product
from random import Random


def observation_range(start, stop, modulus, residue):
    first = start + (residue - start) % modulus
    return range(first, stop, modulus)


def pair_boundaries(start, stop, modulus, residue, shift):
    ticks = observation_range(start, stop, modulus, residue)
    return ({t // 2 for t in ticks if t % 2 == 0},
            {(t - shift) // 2 for t in ticks if t % 2 == 1})


def check_residues():
    cases = 0
    for offset in range(-6, 8):
        shift = 1 - 2 * offset
        for modulus in range(1, 18):
            for residue in range(modulus):
                if shift % modulus:
                    left, right = pair_boundaries(0, 40 * modulus, modulus, residue, shift)
                    assert left.isdisjoint(right)
                    assert len(left ^ right) == 40
                    cases += 1
                    continue
                best = 0
                for start in range(2 * modulus):
                    for size in range(1, 2 * abs(shift) + 4 * modulus + 1):
                        left, right = pair_boundaries(start, start + size, modulus, residue, shift)
                        best = max(best, len(left ^ right))
                        cases += 1
                assert best == 1 + abs(shift) // modulus
    print(f'{cases} residue tests, including sharp bounds and maximal-drift witnesses')


def wall_rows(trace, horizon, rng):
    """Reconstruct the initial half-line under two prescribed moving diagonals."""
    right = [1] * len(trace)
    left = trace
    origin = 3 * horizon
    width = 5 * horizon
    row = 1 << origin
    for depth in range(1, 2 * horizon + 15):
        row |= left[0] << (origin - depth)
        # The moving Rule 30 recurrence solved for its left input.
        right, left = left, [a ^ (b | c) for a, b, c in zip(right[1:], left, right)]
    row |= rng.getrandbits(width - origin - 1) << (origin + 1)
    rows = [row]
    for _ in range(horizon):
        rows.append(((row << 1) ^ (row | (row >> 1))) & ((1 << width) - 1))
        row = rows[-1]
    return lambda t, x: (rows[t] >> (origin + x)) & 1


def check_physical_walls():
    horizon = 144
    rng = Random(427)
    cases = 0
    for clock in (None, 2, 4, 8, 16, 32):
        for sample in range(8):
            if clock is None:
                trace = [rng.getrandbits(1) for _ in range(4 * horizon)]
            else:
                word = [rng.getrandbits(1) for _ in range(clock)]
                if sample == 0:
                    word = [0] * clock
                if sample == 1:
                    word = [t % 2 for t in range(clock)]
                trace = [word[t % clock] ^ (t // clock % 2) for t in range(4 * horizon)]
            cell = wall_rows(trace, horizon, rng)
            spin = lambda t, x: 2 * cell(t, x) - 1
            sigma = lambda k: 2 * trace[k] - 1
            for t in range(horizon + 1):
                assert cell(t, -t) == 1
                assert cell(t, -t - 1) == trace[t]
                assert cell(t, -t - 2) == 0
                if t:
                    assert cell(t, -t + 1) == 1 - trace[t - 1]

            def observed(t, c, lag, span):
                return spin(t, c) * spin(t + lag, c + span - lag)

            for cut, span in ((-1, 1), (-2, 2)):
                for c in (-4, cut, 4):
                    for lag in range(-4, 6):
                        for t in range(24, horizon - 6):
                            m, phase = divmod(t + c - cut, 2)
                            k = t - m
                            boundary = observed(k, c - m, lag, span)
                            if span == 1:
                                expected = sigma(k) if phase == 0 else -sigma(k + lag - 1)
                            else:
                                expected = -1 if phase == 0 else -sigma(k) * sigma(k + lag - 1)
                            assert boundary == expected
                            charges = []
                            for u in range(m):
                                a, x = t - 1 - u, c - u
                                delta = observed(a + 1, x, lag, span) - observed(a, x - 1, lag, span)
                                assert delta in (-2, 0, 2)
                                charges.append(delta // 2)
                            assert observed(t, c, lag, span) == boundary + 2 * sum(charges)
                            cases += 1

            def lag2_rest(t, lag):
                return observed(t - t // 2, -2 - t // 2, lag, 2)

            for a in range(20, 41):
                running = 0
                for t in range(a, horizon - 6):
                    running += lag2_rest(t, 2) - lag2_rest(t, 0)
                    assert abs(running) <= 2

    print(f'{cases} actual Rule 30 ray checks, plus late-window lag-two differences')


def check_lag2_range():
    for p in (2, 4, 8, 16):
        drifts = set()
        for half in product((-1, 1), repeat=p):
            word = half + tuple(-x for x in half)
            holds = sum(word[i] == word[(i+1) % (2*p)] for i in range(2*p))
            drift = -2*p - sum(word[i] * word[(i+1) % (2*p)] for i in range(2*p))
            assert drift == -2 * holds
            drifts.add(drift)
        assert drifts == set(range(-4*p+4, 0, 8))
        print(f'p={p}, complete lag-two drift range {min(drifts)} to {max(drifts)} in steps of 8')


def check_harmonic_windows():
    rng = Random(428)
    checks = 0
    for p in (2, 4, 8, 16, 32):
        for _ in range(12):
            word = [rng.choice((-1,1)) for _ in range(p)]
            word += [-x for x in word]
            rest = lambda t: (-1)**(t//2) * (-1 if t % 2 == 0 else word[(1+t//2) % (2*p)])
            for modulus in (1, 2, 3, 4, 6, 8, 12, 4*p, 12*p, 8*p+2):
                for residue in range(modulus):
                    values = [rest(residue + j*modulus) for j in range(4*p)]
                    if modulus % (4*p) == 0:
                        assert len(set(values)) == 1
                    elif modulus % 4 == 0 and residue % 2 == 0:
                        assert len(set(values)) == 1
                    else:
                        assert sum(values) == 0
                        running = low = high = 0
                        for value in values:
                            running += value
                            low, high = min(low, running), max(high, running)
                        bound = p + 1 if modulus % 2 else max(1, p)
                        assert high-low <= bound
                    checks += 1
    print(f'{checks} harmonic residue controls, including complete freezing when 4p divides M')


if __name__ == '__main__':
    check_residues()
    check_physical_walls()
    check_lag2_range()
    check_harmonic_windows()

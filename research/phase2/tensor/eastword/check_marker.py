"""Verify both rank/potential certificates, with scalar Rule 30 only."""
import struct
import sys

KEEP, ABSENT = 62, 63


def require(ok):
    if not ok:
        raise ValueError("invalid recurrence certificate")


def bits(x, w):
    return [(x >> j) & 1 for j in range(w)]


def tick(row, boundary):
    # row[0] is +1. Lose one unobserved site at the east end.
    return [left ^ (middle | right)
            for left, middle, right in zip([boundary] + row, row, row[1:])]


def next_codes(row):
    for a in (0, 1):
        for b in (0, 1):
            out = tick(tick(row + [a, b], 0), 1)
            yield sum(bit << i for i, bit in enumerate(out))


def marker(x):
    # Rule30GatePulseReturn.next_gap_from_second_white
    return (x & 19) == 3


def check_local():
    # Black, white, black before the white sample, then 10 physical steps
    # to read all six samples. No free inputs are needed in this cone.
    for x in range(16384):
        y = tick(tick(tick(bits(x, 14), 1), 0), 1)
        mark = y[0] and y[1] and not y[4]
        require(mark == marker(sum(b << j for j, b in enumerate(y))))
        gate = [y[0]]
        for _ in range(5):
            y = tick(tick(y, 0), 1)
            gate.append(y[0])
        require(mark == (gate == [1, 0, 0, 0, 0, 1]))


def family(tag):
    return 0 if tag < KEEP else tag


def check(stream, width, charge, bound):
    retained = [0]
    tested = edges = peak = 0
    for w in range(1, width + 1):
        candidates = retained + [x + (1 << (w-1)) for x in retained]
        state = {}
        retained = []
        for x in candidates:
            code, = struct.unpack("<I", stream.read(4))
            rank, tag = divmod(code, 64)
            if tag == KEEP:
                retained.append(x)
            else:
                require(w >= 5)
                if tag == ABSENT:
                    require(not marker(x))
                else:
                    require(tag <= bound)
                    peak = max(peak, tag)
            state[x] = rank, tag
        for x, (r, t) in state.items():
            tested += 1
            for y in next_codes(bits(x, w)):
                edges += 1
                if y not in state:
                    continue
                s, u = state[y]
                require(s <= r)
                if s == r:
                    require(family(t) == family(u))
                    if t < KEEP:
                        require(t >= u + 1 - charge * marker(x))
    require(not retained)
    print(f"W{width} verified {tested} records, {edges} double steps, "
          f"sample count <= {charge} * marks + {peak} on the final tail")


if __name__ == "__main__":
    check_local()
    print("Verified 16384 cones for the five-cell test")
    with open(sys.argv[1], "rb") as source:
        check(source, 32, 53, 52)
        check(source, 34, 49, 54)
        require(not source.read(1))

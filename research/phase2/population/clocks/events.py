"""Run Rule 30 using only changes, and count births/deaths from flip positions.
A state at time t describes the transition from time t to t+1.
"""

from itertools import groupby, product

QUIET = "."
# Unknown neighbourhoods cannot be reached from a binary row.
table = {
    "...": ".",
    "..D": ".",
    "..E": "E",
    "..W": ".",
    ".D.": "W",
    ".DD": "W",
    ".DW": ".",
    ".E.": ".",
    ".W.": "D",
    ".WE": "D",
    "D..": "E",
    "DD.": ".",
    "DDD": ".",
    "DDW": "E",
    "DW.": ".",
    "DWE": ".",
    "E..": "D",
    "E.D": "D",
    "E.W": "D",
    "W..": "W",
    "W.E": ".",
    "WE.": "D",
}


def advance(events):
    """Sparse synchronous update. No binary row or lived/empty distinction."""
    candidates = {j + d for j in events for d in (-1, 0, 1)}
    out = {}
    for j in candidates:
        word = events.get(j - 1, ".") + events.get(j, ".") + events.get(j + 1, ".")
        letter = table[word]
        if letter != ".":
            out[j] = letter
    return out


def recover(flips):
    """Reconstruct the black sites from a finite set of unlabelled flips."""
    if not flips:
        return set()
    lo = min(flips)
    black = set()
    for j in range(max(flips) - 1, lo - 3, -1):
        if (j + 1 in flips) != ((j + 2 not in flips) and (j + 2 in black)):
            black.add(j)
    if min(black, default=lo) <= lo:
        raise ValueError("not a finite-parent mask")
    return black


def census(ordered):
    """Return P, B, D and the actual death sites from increasing flip coordinates."""
    P = 0
    previous = None
    died = set()
    for parity, block in groupby(ordered, key=lambda j: j % 2):
        g = list(block)
        odd = len(g) % 2
        if odd:
            if previous is None:
                raise ValueError("initial parity block must be even")
            died.add(previous)
            P += (g[0] - previous + 1) // 2
        P += sum((g[k + 1] - g[k]) // 2 for k in range(odd, len(g), 2))
        previous = g[-1]
    return P, len(ordered) - len(died), len(died), died


def tagged(x, y):
    return {j: ("D" if j in x else "E" if j + 1 in x else "W") for j in x ^ y}


def tick(row):
    if not row:
        return set()
    return {
        j
        for j in range(min(row) - 1, max(row) + 2)
        if (j - 1 in row) != ((j in row) or (j + 1 in row))
    }


def verify(x):
    y = tick(x)
    events = tagged(x, y)
    assert advance(events) == tagged(y, tick(y))
    assert recover(events.keys()) == x
    assert census(sorted(events)) == (len(x), len(y - x), len(x - y), x - y)
    return y


def rows(w):
    for n in range(1 << w):
        yield {j for j in range(w) if n >> j & 1}


def check():
    visited = set()
    for x in rows(5):
        y = tick(x)
        e = tagged(x, y)
        z = "".join(e.get(j, ".") for j in (1, 2, 3))
        assert table[z] == tagged(y, tick(y)).get(2, ".")
        visited.add(z)
    assert visited == table.keys()
    print("all 32 parent windows,", len(visited), "legal event triples")
    for letter, middle in [("E", "000001010"), ("D", "010110101"), ("W", "010100000")]:
        z = {i - 4 for i, c in enumerate(middle) if c == "1"}
        events = tagged(z, tick(z))
        out = []
        for r in (3, 2, 1):
            out.append("".join(events.get(j, ".") for j in range(-r, r + 1)))
            events = advance(events)
        print(letter, *out)
    n = 0
    for w in range(15):
        for x in rows(w):
            verify(x)
            try:
                a = recover(x)
            except ValueError:
                try:
                    census(sorted(x))
                except ValueError:
                    continue
                raise AssertionError
            assert a ^ tick(a) == x and census(sorted(x))[0] == len(a)
            n += 1
    print("32767 padded parents and same number of candidate masks, valid masks", n)
    x = {0}
    events = {-1: "E", 1: "W"}
    for t in range(1, 514):
        y = verify(x)
        assert events == tagged(x, y)
        if t in [3, 32, 33]:
            print(
                "tick",
                t,
                "groups",
                [
                    (k, len(list(l)))
                    for k, l in groupby(sorted(events), lambda j: j % 2)
                ],
            )
            print("P B D", *census(sorted(events))[:3])
        x = y
        events = advance(events)
    print("standalone event automaton through tick 513 OK")
    # Uniformly drawn eastward masks. Count words lacking a parity reset.
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14):
        count = 0
        for mask in rows(n):
            starts = set()
            for a, b in product((0, 1), repeat=2):
                for i in range(n - 1, -1, -1):
                    a, b = (i in mask) ^ ((not a) & b), a
                starts.add(a)
            count += len(starts) == 2
        assert count == 1 << ((n + 1) // 2)
    print("unresolved from n eastern flip bits, exact counts through 8 and at 10,12,14")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()

"""Rule 30 with each black site labelled by the number of extra black ticks.

The evolving state is a dictionary. Missing keys mean white. At a black
site 0 means that its next tick is white. Only encode() reads a stripe.
"""


def encode(black):
    """Scan a binary row once, from the west. Include an implicit white."""
    ages = {}
    alternating = 0
    previous = False
    for j in range(min(black, default=0), max(black, default=-1) + 1):
        now = j in black
        alternating = alternating + 1 if previous != now else 0
        if now:
            # Across the far western boundary ...001 there is one change.
            ages[j] = alternating
        previous = now
    return ages


def advance(ages):
    """Autonomous countdown rule. Reads only j-4 to j+1 at site j."""

    def west(j):
        return 0 if ages[j - 1] > 0 else ages[j - 2] + 1

    child = {}
    for j in range(min(ages, default=0) - 1, max(ages, default=-1) + 2):
        if j in ages:
            if ages[j]:
                child[j] = ages[j] - 1
        elif (j - 1 in ages) != (j + 1 in ages):
            if j - 1 in ages:
                child[j] = west(j)
            elif j - 2 in ages:
                child[j] = 0
            elif j - 3 in ages:
                child[j] = 2 + west(j - 2)
            else:
                child[j] = 1
    return child


def tick(row):
    return {
        j
        for j in range(min(row, default=0) - 1, max(row, default=-1) + 2)
        if (j - 1 in row) != (j in row or j + 1 in row)
    }


def intervals(sites):
    for j in sorted(sites):
        if j - 1 not in sites:
            k = j
            while k + 1 in sites:
                k += 1
            yield j, k


def gap(row, left, right, ages):
    """Boundaries are the two black sites. Follow the whole gap by direct evolution."""
    w = right - left - 1
    if w < 2:
        return
    e = ages[left]
    # The countdown at the western border (including the launch) alternates.
    other = 0 if e else ages[left - 1] + 1
    for a in range(1, w // 2 + 1):
        old = row
        row = tick(row)
        x, y = left + a, right - a
        assert {x, y} <= (row - old)
        assert not any(j in row for j in range(x + 1, y))
        assert encode(row)[x] == (other if a % 2 else e)
    if w % 2:
        assert encode(row)[y] == encode(row)[x] + 2
    else:
        assert encode(row)[y] == 0


def verify(parent):
    child = tick(parent)
    v = advance(encode(parent))
    assert v == encode(child)
    birth, death = child - parent, parent - child
    for x, y in intervals(death):
        more = int(y + 1 not in child)
        assert more == int(y + 2 in parent)
        assert x - 1 in child and y + 1 + more in child
        if x == y and not more:
            assert y + 1 in birth
        gap(child, x - 1, y + 1 + more, v)
    for x, y in intervals(parent):
        if x != y:
            assert set(range(x + 1, y + 1)) <= death
        if y + 1 in birth and y + 2 in birth:
            assert y + 3 in child & parent and v[y + 2] == v[y + 3] == 0
    active = {j for j in child if j - 1 not in child and j - 2 in child}
    old = {j for j in parent if j - 1 not in parent and j - 2 in parent}
    assert active - old == {j for j in birth if v[j] >= 2}
    for j in active - old:
        w = "".join(str(int(i in parent)) for i in range(j - 3, j + 2))
        assert w in ("10001", "01100")
        assert (j - 2 in birth) == (w == "10001")
        assert (j - 2 in active - old) == (
            "".join(str(int(i in parent)) for i in range(j - 5, j + 2)) == "0110001"
        )
    lo = min(parent, default=0)
    hi = max(parent, default=-1)
    holes = set(range(lo, hi + 1)) - parent
    for x, y in intervals(holes):
        gap(parent, x - 1, y + 1, encode(parent))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for width in range(15):
        for num in range(1 << width):
            verify({j for j in range(width) if (num >> j) & 1})
    print("All 32767 padded words of width 0..14, both slopes and tips verified")
    for w in ("1110001", "0110001"):
        a = encode({j for j, b in enumerate(w) if b == "1"})
        print(w, [a.get(j, -1) for j in range(1, 7)], "new at site 5", advance(a)[5])
    row = {0}
    ages = {0: 1}
    for t in range(1, 513):
        row = tick(row)
        ages = advance(ages)
        assert ages == encode(row)
    print("Autonomous seed replay through tick", t, "population", len(row))

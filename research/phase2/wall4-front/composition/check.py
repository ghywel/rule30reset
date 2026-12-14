"""Independent finite checks for interaction of Rule 30 damage fields. Python 3.10+."""
from itertools import product
from functools import reduce
from operator import xor

ORIGIN = 256


def bit(i):
    return 1 << (ORIGIN + i)


def pack(xs):
    return sum(bit(i) for i in xs)


def bits(word):
    while word:
        b = word & -word
        yield b
        word ^= b


def step(x):
    # Higher bits are further east. No west edge reaches bit zero in these runs.
    return (x << 1) ^ (x | (x >> 1))


def q(d):
    return d & (d >> 1)


def delta(x, d):
    return (d << 1) ^ (d & ~(x >> 1)) ^ ((d >> 1) & ~x) ^ q(d)


def emit(x, mask, horizon):
    """Return rows from individual impulses and new impulses emitted at collisions."""
    waves = list(bits(mask))
    old = x ^ mask
    for _ in range(horizon):
        total = reduce(xor, waves, 0)
        assert total == old ^ x
        yield total
        next_x = step(x)
        births = q(total) ^ reduce(xor, map(q, waves), 0)
        # Propagate each old wave only against the unperturbed trajectory.
        waves = [step(x ^ w) ^ next_x for w in waves] + list(bits(births))
        x = next_x
        old = step(old)


def traces(x, a, b, h):
    xa, xb, xab = x ^ bit(a), x ^ bit(b), x ^ bit(a) ^ bit(b)
    for _ in range(h + 1):
        yield (xa ^ x, xb ^ x, xab ^ x)
        x, xa, xb, xab = map(step, (x, xa, xb, xab))


def verify():
    # Every assignment to the three base cells and the three changes.
    for x, d in product(range(8), repeat=2):
        assert ((step(x ^ d) ^ step(x) ^ delta(x, d)) & 2) == 0

    for base, d in product(range(32), repeat=2):
        x, mask = base << ORIGIN, d << ORIGIN
        y = x ^ mask
        for row in emit(x, mask, 9):
            assert row == x ^ y
            x, y = step(x), step(y)

    for base, gap in product(range(128), range(1, 6)):
        x = base << (ORIGIN - 2)
        parity = 0
        for t, (a, b, ab) in enumerate(traces(x, 0, gap, 24)):
            residual = a ^ b ^ ab
            assert not (residual >> (ORIGIN + t))
            assert bool(residual & bit(t - 1)) == bool(parity)
            parity ^= int(bool(b & bit(t + 1)))

    for a in range(-8, 0):
        for t, (u, v, joint) in enumerate(traces(bit(0), a, 1, 128)):
            r = joint ^ u ^ v
            if a == -1:
                assert bool(r & bit(t - 2)) == bool((t // 2) % 2)
            else:
                assert r == 0

    # Two backgrounds with identical single-flip diagrams over the entire
    # line through tick two, but different joint damage at site -1.
    p, z = [list(traces(pack(range(k, 2)), 0, 1, 2)) for k in (-1, -2)]
    assert [v[:2] for v in p] == [v[:2] for v in z]
    assert (p[2][2] ^ z[2][2]) & bit(-1)
    print("Matched local truth table, impulse sum, pair parity and hidden-background witness.")


def natural():
    # The actual flip set at t is the difference between rows t and t+1.
    # Use bit t for site zero in row t, so old positions need one left shift.
    x = 1
    count = sites = 0
    for t in range(8192):
        y = (x << 2) ^ ((x << 1) | x)
        d = (x << 1) ^ y
        z = (y << 2) ^ ((y << 1) | y)
        assert ((y << 1) ^ z) == (delta(x << 2, d << 1))
        count += q(d).bit_count()
        sites += 2*t + 5
        x = y
    print("8192 natural transitions, one-step mistakes:", count, "/", sites)

    lengths = (1, 2, 4, 8, 16, 32, 64)
    totals = {h: [0, 0, 0, 0] for h in lengths}
    x = bit(0)
    for t in range(128):
        y = step(x)
        copies = [x ^ b for b in bits(x ^ y)]
        ref, joint = x, y
        for h in range(1, max(lengths) + 1):
            ref, joint = step(ref), step(joint)
            copies = [step(c) for c in copies]
            if h in totals:
                truth = joint ^ ref
                pred = reduce(xor, (ref ^ c for c in copies), 0)
                n = 2*(t+1+h)+1
                assert (truth | pred) < bit(t+2+h)
                assert not ((truth | pred) & (bit(-t-1-h)-1))
                values = [n, truth.bit_count(), pred.bit_count(), (truth ^ pred).bit_count()]
                totals[h] = [a+b for a, b in zip(totals[h], values)]
        x = y
    print("h  sites  changed  predicted  errors  error rate  correlation")
    for h, (n, a, b, e) in totals.items():
        both = (a+b-e)//2
        phi = (n*both-a*b)/(a*(n-a)*b*(n-b))**0.5
        print(h, n, a, b, e, f"{e/n:.5f}", f"{phi:.5f}")


if __name__ == "__main__":
    verify()
    natural()

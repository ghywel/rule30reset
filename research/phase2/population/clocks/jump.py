"""Read through a known constant spell at site 0.

Packed words always have the nearest bit at bit 0. A record carries the
original colour, first flip time L and (for white) time d of prior black
drive on site +1. Use Record.from_row on a finite set of black sites,
or provide the record when the lifetime is already known. Precondition:
the record and the row agree. Unobserved parts of a row need not be built.
"""

from dataclasses import dataclass


def read(row, start, step, h):
    return sum((start + step * i in row) << i for i in range(h))


def extra(row, j):
    a = 0
    while (j - a in row) != (j - a - 1 in row):
        a += 1
    return a


def west(x, h, L, mode, inverse=False):
    """Transport h western bits to the first flip, or undo the transport.

    -1 is black, 0..3 are the four white cases with d clipped at 3.
    """
    mask = (1 << h) - 1

    # Backwards, the last step is always included for the exceptional case d=2.
    def step(t, x):
        if mode in (0, 1):
            a = 1 - mode
            b = 0
        else:
            a = int(mode != -1) ^ ((L - t) & 1)
            b = int(t != L - 1) if mode == 2 else a
        if not inverse:
            return (x ^ ((x << 1) | a | (x << 2) | (a << 1) | b)) & mask
        ans = 0
        for i in range(h):
            u = ((x >> i) & 1) ^ (a | b)
            ans |= u << i
            a, b = u, a
        return ans

    # The two supplied phases repeat after two ticks. Each group of
    # three additional bits increases a common period by at most four.
    n = L - 1 if mode == 2 else L
    period = 1 << (1 + (2 * h + 2) // 3)
    indices = range(n % period)
    if inverse and mode == 2:
        x = step(L - 1, x)
    for i in reversed(indices) if inverse else indices:
        x = step(i, x)
    if not inverse and mode == 2:
        x = step(L - 1, x)
    return x


def left_going(x, width, n):
    """A westward-travelling block with white exterior. Cycle reduction."""
    mask = (1 << width) - 1
    seen = {}
    while n:
        if x in seen:
            n %= seen[x] - n
            if not n:
                break
            seen.clear()
        seen[x] = n
        x = ((x << 2) ^ ((x << 1) | x)) & mask
        n -= 1
    return x


def descend(left, centre, right, h):
    """Return the next h centre bits from the radius-h block at the flip."""
    out = 0
    for i in range(h):
        v = (left & 1) ^ (centre | (right & 1))
        left = (left >> 1) ^ (left | left << 1 | centre)
        right = (right << 1 | centre) ^ (right | right >> 1)
        centre = v
        out |= v << i
    return out


@dataclass(frozen=True)
class Record:
    black: bool
    L: int
    d: int = 0

    @classmethod
    def from_row(cls, row):
        if not row:
            raise ValueError("the empty row has no flips")
        if 0 in row:
            return cls(True, extra(row, 0) + 1)
        p = min((-j for j in row if j < 0), default=float("inf"))
        q = min((j for j in row if j > 0), default=float("inf"))
        if p < q:
            return cls(False, p, 0)
        if q < p:
            return cls(False, q, 1)
        m = p - 1
        a = extra(row, -p)
        if m % 2:
            a = 0 if a else 1 + extra(row, -p - 1)
        return cls(False, m + a + 2, a + 2)

    @property
    def mode(self):
        return -1 if self.black else min(self.d, 3)

    def left(self, row, h):
        return west(read(row, -self.L - 1, -1, h), h, self.L, self.mode)

    def right(self, row, h):
        if h < 1:
            return 0
        if self.black:
            if self.L >= 9 * ((h + 1) // 2):
                return sum(1 << i for i in range(1, h, 2))
            m = 0
            n = self.L
        else:
            if self.d and self.d >= 9 * (h // 2):
                return sum(1 << i for i in range(0, h, 2))
            m = self.L - self.d
            n = self.d
        z = left_going(read(row, m + 1, 1, n + h), n + h, m)
        for _ in range(n):
            z = ((z << 1) | int(self.black)) ^ (z | z >> 1)
        return z & ((1 << h) - 1)

    def post(self, row, h):
        """Bits on ticks L+1,...,L+h, including the stronger black relay shortcut."""
        if h < 1:
            return 0
        if self.black and self.L >= 7 * ((h + 3) // 4) + 2:
            r = sum(1 << i for i in range(1, h, 2))
        else:
            r = self.right(row, h)
        return descend(self.left(row, h), int(not self.black), r, h)

    def one(self, row):
        """The first bit after the flip."""
        L = self.L
        a = int(-L - 1 in row)
        if self.black:
            return a ^ (((L + 1) // 2) & 1) ^ (self.right(row, 1) & 1)
        return 1 ^ a ^ ((L, 0, L - 1, L // 2)[self.mode] & 1)

    def next_wait(self, row):
        """Duration of the whole next spell, for a consistent finite row."""
        h = 1
        while True:
            q = self.following(row, h)
            if q is not None:
                return q
            h *= 2

    def following(self, row, h):
        """Return length of the next spell if ≤h, otherwise None.

        For white starts and black starts with L≥9 this needs zero east bits
        beyond the supplied record. For a short black start evaluate the east.
        """
        w = self.left(row, h)
        if not self.black:
            target = sum(1 << i for i in range(1, h, 2))
        else:
            e = 2 if self.L >= 9 else self.right(row, h)
            m = (e & -e).bit_length() - 1 if e else h
            target = (1 << m if m < h else 0) | sum(
                1 << i for i in range(m + 1, h) if not i % 2
            )
        z = w ^ target
        return (z & -z).bit_length() if z else None

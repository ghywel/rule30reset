"""Encode a free message in a 31-wave. Decode a single rotated, aged snapshot.

All indices increase eastwards. No clock, phase, message or initial state goes
into the decoder. The message length is part of the known format.
"""

from random import Random

W = "0000111010110111110011000101001"
START = "110011110010"


def background(n):
    assert n > 0 and n % 31 == 0
    return (W[2:] + W[:2]) * (n // 31)


def flip(c):
    return "10"[int(c)]


def limit(n, size):
    r = 12 + size
    return (13 * n - 47 - 13 * (2 * r + 11)) // 17


def encode(n, message):
    r = 12 + len(message)
    assert set(message) <= set("01") and limit(n, len(message)) >= 0
    w = background(n)
    return START + message + flip(w[r]) + w[r + 1 :]


def spin(x, by):
    by %= len(x)
    return x[by:] + x[:by]


def step(x):
    return "".join(
        str(int(a) ^ int(max(b, c))) for a, b, c in zip(spin(x, -1), x, spin(x, 1))
    )


def back(y):
    """010 in the child at i forces x[i-1] = 1, x[i-2] = 1 - y[i-1].
    Scan to the west. Check the wrap before accepting the candidate.
    """
    n = len(y)
    i = (y + y[:2]).find("010")
    if i < 0:
        raise ValueError("reset unavailable")
    x = ["?"] * n
    i = (i - 1) % n
    x[i - 1], x[i] = flip(y[i]), "1"
    for k in range(1, n - 1):
        j = (i - k) % n
        x[j - 1] = str(int(y[j]) ^ int(max(x[j], x[(j + 1) % n])))
    answer = "".join(x)
    if step(answer) != y:
        raise ValueError("no predecessor")
    return answer


def decode(y, size):
    n = len(y)
    r = 12 + size
    w = background(n)
    # The long exact substring includes both fixed ends. Python's substring
    # search reports its first occurrence, which suffices on a valid snapshot.
    clue = flip(w[r]) + w[r + 1 :] + START
    for t in range(limit(n, size) + 1):
        pos = (y + y).find(clue)
        if 0 <= pos < n:
            by = (r - pos) % n
            original = spin(y, -by)
            return original[12:r], t, by
        if t < limit(n, size):
            y = back(y)
    raise ValueError("outside the guaranteed family")


def test():
    random = Random(559)
    for n, size, trials in [(62, 3, 8), (93, 5, 32), (310, 20, 20), (930, 100, 3)]:
        tmax = limit(n, size)
        for i in range(trials):
            message = format(
                i if trials == 2**size else random.getrandbits(size), f"0{size}b"
            )
            x = encode(n, message)
            t = tmax if i % 2 == 0 else random.randrange(tmax + 1)
            for _ in range(t):
                x = step(x)
            by = random.randrange(n)
            assert decode(spin(x, by), size) == (message, t, by)
        print(f"N={n}  free bits={size}  guaranteed through {tmax}  {trials} decoded")


if __name__ == "__main__":
    test()

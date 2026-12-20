"""The single-site test for western prefixes under the seed's centre word.

For each n in [11,4096] and each western distance i in [1,n] a finite row
agrees at the centre on ticks 0..n. It has at least one black cell at
distances 1..n west but a white ith cell.
This result concerns general rows, not only the singleton. Realizations are
checked forward before any projection onto shorter windows.
"""

def trace(row, n):
    """Bit n is site zero. Bit n+j is site j. Output is oldest bit first."""
    out = 0
    for t in range(n+1):
        out |= ((row >> n) & 1) << t
        row = (row << 1) ^ (row | (row >> 1))
    return out


def west(n, c, east):
    """Given an eastern half and centre c, reconstruct n western sites."""
    # Initial site +1 is the low bit.
    y, mask = east, 0
    for t in range(n):
        z = (c >> t) & 1
        mask |= (z | (y & 1)) << t
        y = (z | (y << 1)) ^ (y | (y >> 1))
    # Two temporal columns recover the initial west, nearest bit first.
    v, w, d = c, mask ^ (c >> 1), 0
    for i in range(n):
        d |= (w & 1) << i
        v, w = w, (w >> 1) ^ (v | w)
    return d


def check(n):
    c = trace(1 << n, n)
    assert west(n, c, 0) == 0
    assert c & 2047 == int('11011100110'[::-1], 2)
    words = []
    for east in [3, 4, 7, 8, 9, 14, 15, 16, 17, 18, 19, 28, 29]:
        d = west(n, c, east)
        row = (east << (n+1)) | (1 << n) | int(f'{d:0{n}b}'[::-1], 2)
        assert trace(row, n) == c
        words.append(d)

    # Only a site shared by all nonempty western prefixes can be a detector.
    # The singleton realizes an all-white prefix, so no other Boolean function
    # of one bit could distinguish the two outcomes at these sites.
    candidates = {}
    for m in range(1, n+1):
        mask = (1 << m)-1
        shared = mask
        for word in words:
            if word & mask:
                shared &= word
        if shared:
            candidates[m] = [j+1 for j in range(m) if (shared >> j) & 1]
    return candidates


if __name__ == '__main__':
    left = check(4096)
    assert left == {1:[1], 2:[1,2], 3:[3], 4:[3], 5:[3,5], 6:[3,5], 7:[7], 10:[10]}
    print('All single-site detectors through 4096 refuted except (width: sites)')
    print(left)

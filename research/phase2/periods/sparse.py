"""Which white arrivals can still hide a first difference?

At a chosen white tick t let r[0] be the length of the black run just
before t, r[1] the length before the previous white, and so on. A full
period with k white letters has length sum(r)+k. The tests below allow
nonprimitive periods. Strip bit 0 is nearest the centre. State masks are
packed integers with one bit per strip state.
"""
import json
from functools import lru_cache

SPANS = [0, 9, 23, 48, 139]  # Rule30FivePairRelay
WIDTHS = [9, 11, 13, 15]
CYCLES = 8


def relay(d):
    """Rule30FivePairRelay.need (d / 4 + 1). Upper bound is exclusive."""
    j = d // 4 + 1
    return 7*j + 2 - max(j-2, 0)//5


def predecessor(width):
    """Invert one tick, leaving the eastern incoming bit free.

    Each coordinate of a possible output strip is paired with two extra
    input bits at the east. Recover the input one site at a time, overwriting
    output bits from east to west. Filter on the recovered centre and
    existentially forget the unknown incoming bit.
    """
    n = 1 << width
    universe = (1 << (4*n))-1
    ones = [universe // ((1 << (1 << j))+1) << (1 << j)
            for j in range(width+2)]
    moves = []
    for j in reversed(range(width)):
        change = ones[j+1] | ones[j+2]
        moves.append((1 << j, universe ^ change, change & ~ones[j], change & ones[j]))
    # Compact the even bit positions, merging blocks of length 1,2,4,...
    # The compaction masks must cover 2*n bits.
    compress = [(1 << j, ((1 << (2*n))-1) // ((1 << (2 << j))+1))
                for j in range(width)]
    base = (1 << (2*n))-1
    select = base & ~ones[0]

    @lru_cache(maxsize=1024)
    def pred(A, c):
        if not A:
            return 0
        T = A | A << n
        T |= T << (2*n)
        for stride, keep, lo, hi in moves:
            T = (T & keep) | ((T & lo) << stride) | ((T & hi) >> stride)
        T = ((T | T >> (2*n)) >> c) & select
        for stride, mask in compress:
            T = (T | T >> stride) & mask
        return T
    return pred


def check():
    # Independent forward replay of the whole strip relation, one target
    # state at a time, for all narrow widths.
    for w in range(1,8):
        n = 1 << w
        pred = predecessor(w)
        for c in (0,1):
            masks = [0]*n
            for x in range(n):
                for z in (0,1):
                    row = [c] + [(x >> i)&1 for i in range(w)] + [z]
                    y = sum(((30 >> (4*row[i]+2*row[i+1]+row[i+2]))&1) << i for i in range(w))
                    masks[y] |= 1 << x
            for y, mask in enumerate(masks):
                assert pred(1 << y, c) == mask


def search(w):
    pred = predecessor(w)
    universe = (1 << (1 << w))-1
    root = (universe//3, 2*(universe//3))

    def step(pair, c):
        return pred(pair[0], c), pred(pair[1], c)

    def cycle(pair, runs):
        for r in runs:
            for _ in range(r):
                pair = step(pair, 1)
                if 0 in pair:
                    return pair
            pair = step(pair, 0)
            if 0 in pair:
                break
        return pair

    def extend(pair, runs, length):
        k = len(runs)+1
        for r in range(min(relay(length), SPANS[k]-length)):
            if 0 in pair:
                return
            further = step(pair, 0)
            if 0 not in further:
                q = length + r + 1
                current = runs+(r,)
                yield k, q, current, further
                if k < 4:
                    yield from extend(further, current, q)
            pair = step(pair, 1)

    # For each k, find the largest ambiguous period after one cycle and
    # after CYCLES turns. Re-test only records at or above the best so far.
    result = [None]+[dict(one=0, count=0, many=0, maximizers=[]) for _ in range(4)]
    for k, p, runs, pair in extend(root, (), 0):
        row = result[k]
        row['count'] += 1
        row['one'] = max(p, row['one'])
        if p < row['many']:
            continue
        seen = {pair}
        for _ in range(CYCLES-1):
            pair = cycle(pair, runs)
            if 0 in pair or pair in seen:
                break
            seen.add(pair)
        if 0 not in pair:
            if p > row['many']:
                row['many'] = p
                row['maximizers'] = []
            row['maximizers'].append(runs)
    return result[1:]


if __name__ == '__main__':
    check()
    for width in WIDTHS:
        print(json.dumps(dict(width=width, cycles=CYCLES, results=search(width)),
                         separators=(',', ':')), flush=True)

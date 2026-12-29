"""Pair two arbitrary requested traces. Check the entire growing claimed rows and record."""
import sys
from drive import launch, step
from quartet import start, verify, centre
from verify import check


def run(one, two, tables, paths):
    assert len(one) == len(two) and one and set(one+two) <= set('01')
    west, q, _, choices = tables
    assert q[8*(start-2**25):8*(start-2**25+1)] == b'\xff'*8

    def advance(x, s, t):
        slot = sum(int(v) << j for j, v in enumerate(s[t+1:t+7]))
        return next(y for y in choices(x) if centre(y) == int(s[t])
                    and (q[(y-2**25)*8+slot//8] >> (slot%8)) & 1)

    def mask(row, j, n):
        return (row >> j) & ((1 << n)-1)

    def stamp(old, new, k):
        # Measure the 104-cell interval separately by residue. The rest agrees pointwise.
        idx = [2*((old >> (k+j)) & 1) + ((new >> (k+1+j)) & 1) for j in range(104)]
        return [[(len(c), sum(c)) for tag in range(4)
                 for c in [[i-90 for i in range(r, 104, 26) if idx[i] == tag]]] for r in range(26)]

    seed = 1
    for _ in range(179):
        seed = step(seed)
    rows = [seed, seed]
    a = b = start
    for t in range(179, 192+len(one)):
        i = t-192
        if i >= 0:
            a, b = advance(a, one, i), advance(b, two, i)
        k = t-112
        records = []
        for j, row in enumerate(rows):
            p, l = mask(row, k, 22), (row >> (k-1)) & 1
            w = west[p][l]
            check(22, p, l, w)
            tiles = [path[t-178] for path in paths] if i < 0 else ([a,b,b,a] if j == 0 else [b,a,a,b])
            for r, y in enumerate(tiles):
                startpos = k+22+26*r
                assert (row >> (startpos-1)) & 1
                check(26, mask(row, startpos, 26), 1, y)
            block = w + sum(y << (22+26*r) for r, y in enumerate(tiles))
            real = step(row)
            claimed = (real & ~(((1 << 126)-1) << (k+1))) | (block << (k+1))
            assert not (claimed ^ real) & ~(row << 1)
            alive = claimed & (row << 1)
            assert not alive & (alive >> 1)
            assert claimed.bit_length() == 2*t+3 and claimed & 1
            if i >= 0:
                assert ((claimed >> (t+1)) & 1) == int((one, two)[j][i])
            records.append(stamp(row, claimed, k+22))
            rows[j] = claimed
        assert records[0] == records[1] and not (rows[0] ^ rows[1]) & ~(((1 << 104)-1) << (k+23))
    print('matched', len(one), 'ticks per trace, same exterior and four event records in every residue mod 26')


if __name__ == '__main__':
    paths, _ = verify()
    tables = launch()
    if len(sys.argv) > 1:
        run(sys.argv[1], sys.argv[2], tables, paths)
    else:
        run('0'*256, '1'*256, tables, paths)
        run('01'*512, ''.join(str(i.bit_count()%2) for i in range(1024)), tables, paths)

"""Test the 786-tick obstruction from R372 using only prior.row at tick 2**24 - 1."""
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("enable assertions")

N, CUT, H = 1 << 24, 12_695_131, 786
W = 2*N - 1 - CUT
D = -3_274_722_294
PHASE = (-229, -627, 4393, 2045, -8057, 2489, 5483, -4843,
         -1861, 1689, -2983, -2691, -3771, 1995, 983, 555,
         -5007, 1701, 295, -3029, 3765, -2345, 3633, -1343,
         -235, 2669, -969, -1213, -3679, 1895, 1033, -1929)
POS = ('10000', '01101', '01110', '01111')
NEG = ('00000', '11101', '11110', '11111')


def threshold():
    # R372 caps for 156 five-row groups followed by four rows.
    assert W == 20_859_300 and H == 2 + 156*5 + 4
    west = sum(PHASE[i % 32] for i in range(H))
    assert west == -253_248
    u = W + 6
    fives = sum(u + 10*j + 12 for j in range(156))
    q, r = divmod(u + 1560 - 6, 7)
    four = 6*q + (12, 14, 14, 16, 16, 16, 18)[r]
    assert (fives, four) == (3_254_174_508, 17_880_750)
    need = -D - west - fives - four
    assert need == 2_920_284
    return (need - 4) // 2


def counts(x, width):
    # Earliest site at low bit. Two known western zeros and two exterior zeros.
    # All words (including the shorter ones) use the same width starting sites.
    low = (1 << width) - 1
    z = x << 2
    out = {}
    for word in POS + NEG + ('0111', '1111'):
        hits = low
        for j, bit in enumerate(word):
            b = z >> j
            hits &= b if bit == '1' else ~b
        out[word] = hits.bit_count()
    return out


def score(c):
    exact = sum(c[s] for s in POS) - sum(c[s] for s in NEG)
    upper = c['10000'] + c['01101'] + c['0111'] - c['1111']
    assert upper - exact == c['00000'] + c['11101']
    return exact, upper


def check():
    # Independent scalar verification on all five-bit inputs, then on short
    # suffixes with all preceding bits compatible with the two known zeros.
    def tick(s):
        return ''.join(str((30 >> int(s[j:j+3], 2)) & 1) for j in range(len(s)-2))
    for i in range(32):
        a = format(i, '05b')
        assert (a in POS) - (a in NEG) == (tick(a) == '100') - (tick(a) == '000')
    for width in range(1, 10):
        for i in range(1 << (width-1), 1 << width):
            s = format(i, '0%db' % width)[::-1]
            padded = '00' + s + '00'
            c = counts(i, width)
            for word, v in c.items():
                assert v == sum(padded.startswith(word, j) for j in range(width))
            exact, _ = score(c)
            for a in ('00', '01', '10', '11'):
                y = tick(a + padded)
                z = tick(y + '00')
                assert len(y[2:]) == width+2 and len(z) == width+4
                pair = sum(2*q.count('1') - len(q) for q in (y[2:], z))
                assert pair == 2*exact + 2 + 2*z[:2].count('1') - 2
    print('All 32 local words and 2,044 short cases verified.')


def main(path):
    check()
    limit = threshold()
    print('Minimum C needed for a tie', limit)
    raw = Path(path).read_bytes()
    assert len(raw) == ((2*N - 1 + 63)//64)*8
    row = int.from_bytes(raw, 'little')
    assert row.bit_length() == 2*N-1 and row & 1
    x = row >> CUT
    assert (row >> (CUT-2)) & 3 == 0
    assert 2*(row.bit_count()-x.bit_count()) - CUT == PHASE[-1]
    assert x.bit_count() == 10_430_468
    zeros = ~x & ((1 << W)-1)
    print('Unpadded 000 count', (zeros & (zeros >> 1) & (zeros >> 2)).bit_count())
    c = counts(x, W)
    print('Window counts', c)
    exact, upper = score(c)
    print('C', exact, 'four-count upper bound', upper)
    print('Upper bound on D(N+786) from C', 2*(exact-limit))
    print('Upper bound from four counts', 2*(upper-limit))
    print('Excluded by C' if exact < limit else 'Inconclusive')


if __name__ == '__main__':
    main(sys.argv[1])

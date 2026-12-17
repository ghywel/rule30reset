"""Check the shallow cases of Visibility.stripe_visible with the Rule 30 table.

Read the west from -1 outwards. Keep d matching bits of 1010..., then
either the next stripe bit or its complement. For each choice enumerate
all d+2 bits from the centre eastwards. These 2d+3 cells determine the
centre through tick d+1. A common centre history hides the difference.
This finite check complements the proof for all d >= 9.
"""


def trace(row):
    """A row in spatial order from left to right, with the centre in the middle."""
    out = []
    while row:
        out.append(row[len(row) // 2])
        row = ''.join(str((30 >> int(row[i:i+3], 2)) & 1) for i in range(len(row)-2))
    return ''.join(out)


def cases(west):
    width = len(west) + 1
    for i in range(1 << width):
        row = west[::-1] + format(i, f'0{width}b')
        yield trace(row), row


def main():
    assert trace('11100') == trace('01111') == '101'
    print('depth   hidden histories   black arrival possible')
    for d in range(10):
        same = ('10' * 5)[:d+1]
        departure = same[:-1] + str(1 - int(same[-1]))
        left = dict(cases(departure))
        right = dict(cases(same))
        hidden = left.keys() & right.keys()
        black = any(centre[d] == '1' for centre in left)
        print(f'{d:5} {len(hidden):18}   {black}')
        assert bool(hidden) == (d < 8)
        assert black == (d < 9)
    # At d = 8 the west starts 101010100. Tick 8 is black.
    assert trace('001010101' + '1010001000') == '1010101011'


if __name__ == '__main__':
    main()

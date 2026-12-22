"""Verify shorter sufficient initial prefixes with every later site arbitrary.
Read alongside verify.py. The uppermost cell of a known block, if black, masks the next unknown parent.
"""
from verify import ROWS, LOCK, L, WORD, WIDTH
for row, known in zip(ROWS, [360, 372]):
    assert row.bit_length() <= known
    x = row
    width = known
    for t in range(4 * L):
        assert width >= (20 if not t % 4 else 1)
        if t % 4 == 0:
            assert x & 1 == int(WORD[t//4])
        width -= 1 - (x >> (width-1) & 1)
        x = ((x << 1) + int(t % 4 != 0)) ^ (x | (x >> 1))
        x &= (1 << width) - 1
    assert width >= WIDTH and x & ((1 << WIDTH)-1) == LOCK
    print(f"{known} initial bits suffice to force {WIDTH} bits at sample {L}.")

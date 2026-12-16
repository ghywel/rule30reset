"""Independent replay through 4096 ticks using whole signed integers, east = bit 0."""
from pathlib import Path

rows = Path(__file__).with_name("seed.txt").read_text().splitlines()
want = {int(line.split()[0]): list(map(int, line.split()[1:]))
        for line in rows if line[0].isdigit()}
a = 1
even = 1
counts = [0] * 9
for t in range(4096):
    signed = (a & even) - (a & (even << 1))
    digit = (signed >> t) & 1
    b = a ^ ((a << 1) | (a << 2))
    if t == 0:
        counts[:5] = [1] * 5
    else:
        east = a & ((1 << t) - 1)
        run = t - east.bit_length()
        z, zp = (a >> (t-1)) & 1, (b >> t) & 1
        base = int(t % 2 == 0) ^ z ^ zp
        assert digit == (base ^ (run >= 3 and run % 2))
        terms = (digit, digit and run < 3, digit or run >= 3, digit and run < 4,
                 digit or run >= 4, run >= 4, digit != base, (-1)**t * z * zp, digit-base)
        counts = [v + add for v, add in zip(counts, terms)]
    if t+1 in want:
        assert counts == want[t+1], (t+1, counts, want[t+1])
    a, even = b, (even << 2) | 1
print("All nine dyadic fields agree through N=4096 using direct signed integers.")

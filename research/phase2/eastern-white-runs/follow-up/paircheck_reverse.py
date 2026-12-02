"""Independent reverse-packed singleton check for the unconditional lag-two implication."""
from collections import deque

row = 1
windows = deque(maxlen=3)
totals = [0] * 4
for t in range(131074):
    if t >= 2:
        # Bits in descending significance correspond to sites 0,+1,+2.
        windows.append((row >> (t-2)) & 7)
    a = t-2
    if 65536 <= a < 131072:
        x, y, z = windows
        if (x & 3) == (z & 3):
            totals[(a-65536)//16384] += 1
            assert (x >> 2) == (y >> 2), (a,x,y,z)
    row = row ^ ((row << 1) | (row << 2))
print(totals, sum(totals))

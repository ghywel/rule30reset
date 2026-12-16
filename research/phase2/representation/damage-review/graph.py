"""Emit an untrusted table of reachable common column pairs for Nine.lean.in.
Each entry packs two nine-bit words and the indices of its two successors."""
from pathlib import Path


def child(a, b, x):
    word = 0
    for t in range(9):
        word |= x << t
        x ^= ((a | b) >> t) & 1
    return b, word


states = [(0, 0)]
idx = {states[0]: 0}
encoded = []
for a, b in states:
    entry = a + (b << 9)
    for x in (0, 1):
        s = child(a, b, x)
        if s not in idx:
            idx[s] = len(states)
            states.append(s)
        entry += idx[s] << (18 + 12*x)
    encoded.append(entry)
assert len(states) == 1466
src = Path(__file__).with_name("Nine.lean.in").read_text()
chunks = [hex(sum(x << (42*j) for j, x in enumerate(encoded[i:i+32])))
          for i in range(0, len(encoded), 32)]
print(src.replace("-- PAIRS", "def data : Array Nat := #[\n  " + ",\n  ".join(chunks) + "]"))

"""First empty sites in M320's sample. Compare with M320's finite dictionary."""
from collections import Counter
from pathlib import Path
import sys

data = Path(sys.argv[1]).read_bytes()
assert len(data) == 33 * 2**20
# Small-endian WCE, so integer 1 is 100 in spatial order.
trip = [((data[i-1] >> 7) | (data[i] << 1)) & 7 for i in range(16, len(data), 33)]
names = ['000', '100', '010', '110', '001', '101', '011', '111']
sym = ''.join('B' if x & 2 else 'b' if x & 1 else 'a' for x in trip)
forbidden = set((Path(__file__).parent / '../west/min22.txt').read_text().splitlines())
assert len(forbidden) == 16000
masks, ends, examples, latest = Counter(), Counter(), {}, {}
same_at_centre = 0
for s in range(2, 1048175):
    t = s
    while (trip[t] | trip[t+1]) == 7:
        t += 1
    d = t+1-s
    empty = 7 ^ (trip[t] | trip[t+1])
    masks[''.join(ch for j,ch in enumerate('WCE') if (empty >> j) & 1)] += 1
    if not empty & 2:
        continue
    ending = tuple(trip[max(s, t-2):t+1])
    forced = ending == (4,7,0)
    assert forced == any(sym[t+1-k:t+1] in forbidden for k in range(3, min(d, 22)+1))
    same_at_centre += forced
    desc = ' '.join(names[a] for a in ending)
    ends[desc] += 1
    if d > latest.get(desc, 0):
        latest[desc], examples[desc] = d, s
print('First empty masks', sorted(masks.items()))
print('First break includes C', sum(ends.values()), 'inevitable', same_at_centre)
for desc in sorted(ends, key=lambda name: (len(name), name)):
    print(desc, ends[desc], 'max wait', latest[desc], 'first at', examples[desc])

# Compare all 2^D eastern cones of three launches with long waits.
def trial(T, D):
    base = int.from_bytes(data[33*T:33*T+33], 'little')
    m = (1 << D)-1
    y = (base >> 129) & m
    w = base & ((1 << 129)-1)
    def first(row):
        for i in range(1,D+1):
            child = (row << 1) ^ (row | (row >> 1))
            if not ((row | child) >> 128) & 1:
                return i
            row = child
        return D+1
    assert first(base) == D
    edits = [u for u in range(1 << D) if first(w | ((y ^ u) << 129)) > D]
    print('T',T,'actual',D,'east cones allowing longer',len(edits),'of',1<<D)
    if not edits:
        return
    change = min(edits, key=lambda u: (u.bit_count(), u))
    row = w | ((y ^ change) << 129)
    print('  flip', [i+1 for i in range(D) if change >> i & 1])
    for label, r in [('actual',base), ('edited',row)]:
        bands = []
        for i in range(D+1):
            if i+4 >= D:
                bands.append(''.join(str(r >> j & 1) for j in range(127,131)))
            r = (r << 1) ^ (r | (r >> 1))
        print(' ', label, 'W C E +2', *bands)
for case in ['001 111 000','011 110 101','100 111 000']:
    trial(examples[case],latest[case])

"""Reads founders.txt. For each row: the time shift s that aligns wheel 53,206 with the seed's (period
16), whether wheel 53,208 is then the seed's word or its complement (the two branches after the white
wheel 53,207), and whether wheel 87,867 is a time shift of the seed's period-32 word."""
import re
d = {}
for line in open('founders.txt'):
    m = re.match(r'(\S+) d\((\d+)\): ([01]+)', line)
    if m: d[(m.group(1), int(m.group(2)))] = m.group(3)
S6, S8, S67 = d[('1', 53206)][:16], d[('1', 53208)][:16], d[('1', 87867)][:32]
for r in ['3fe5d', '3fd5d', '2e9ff', '2eaff']:
    w6, w8, w67 = d[(r, 53206)], d[(r, 53208)], d[(r, 87867)]
    s = next(s for s in range(16) if all(w6[t] == S6[(t + s) % 16] for t in range(64)))
    same = all(w8[t] == S8[(t + s) % 16] for t in range(64))
    comp = all(w8[t] != S8[(t + s) % 16] for t in range(64))
    shift32 = any(all(w67[t] == S67[(t + u) % 32] for t in range(64)) for u in range(32))
    print(r, 'shift', s, '| wheel 53,208:', 'seed branch' if same else ('other branch' if comp else 'neither'),
          '| wheel 87,866 white:', set(d[(r, 87866)]) == {'0'}, '| wheel 87,867 = seed period-32 word:', shift32)

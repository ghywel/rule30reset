"""claudeM5 (M326). The facts behind S54's credits, checked against the published sources.

usage: python3 -I provenance.py FULL.lean KIT_ROOT

Condrey: dcondrey/rule30 at 3bf7ccfb, experiments/rule30/bare-wall-return/RESULTS.md (sections 1, 3 and 4) and
experiments/rule30/safe-invariant/RESULTS.md (sections 1 and 2). Research map: Russell Foltz-Smith,
https://un1crom.github.io/rule30/rule30-research-map.html#wall. The words and lists below are copied from those pages.
"""
import itertools
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit('assertions required')
full, kit = Path(sys.argv[1]).read_text(encoding='utf-8'), Path(sys.argv[2])


def block(x):
    for c in (0, 1, 1, 1):
        x = (2 * x + c) ^ (x | (x >> 1))
    return x


def samples(x, n):
    row = [(x >> i) & 1 for i in range(4 * n + 1)]
    out = []
    for t in range(4 * n + 1):
        if t % 4 == 0:
            out.append(row[0])
        w = [int(t % 4 > 0)] + row
        row = [w[i] ^ (w[i + 1] | w[i + 2]) for i in range(len(row) - 1)]
    return out


# 1. The slip: Condrey's sigma_k = b_(k+28) XOR b_k on the row 12002928 has this list (section 4), with 28 black samples.
b = samples(12002928, 330)
slips = [k for k in range(302) if b[k] != b[k + 28]]
assert slips == [1, 8, 9, 11, 12, 14, 136, 138, 148, 151, 154] and sum(b) == 28
print('slip lists agree on 12002928:', slips, 'with', sum(b), 'black samples')

# 2. The five-hit word: return gaps 3, 10, 2, 10, 3 (section 3).
hits = [i for i in (0, 3, 6, 16, 18)]
gaps = [(hits[(i + 1) % 5] - hits[i]) % 28 for i in range(5)]
assert sorted(gaps) == [2, 3, 3, 10, 10] and gaps[1:] + gaps[:1] == [3, 10, 2, 10, 3]
end = 15
while b[end] == ((end - 15 + 7) % 28 in hits):
    end += 1
print('the row follows the five-hit word from sample 15 through', end - 1)

# 3. No two consecutive black samples, for any row (section 1). Cell 1 after a block reads cells 1 to 5.
assert not any(y & 1 and block(y) & 1 for y in range(32)) and all((block(y) ^ block(y % 32)) % 2 == 0 for y in range(1 << 12))
print('two consecutive samples are never both black, for all 32 assignments of cells 1 to 5')

# 4. The closed set in four_attained against C_m = P^m Q_A H_A + P^m Q_B H_B (safe invariants, section 2).
P, QA, QB = '0100110', '01010110', '00100101'
HA = [g for g in itertools.product((0, 1), repeat=5) if g[0] == 0 and (g[1] or not (g[2] or g[3]))]
HB = [g for g in itertools.product((0, 1), repeat=5) if (not g[0] or (g[1] and g[2] and g[4])) and (not (g[2] and g[3]) or g[1])]
assert (len(HA), len(HB)) == (10, 16)


def family(m):
    word = lambda q, g: P * m + q + ''.join(map(str, g))
    return {sum(int(c) << i for i, c in enumerate(word(q, g))) for q, h in ((QA, HA), (QB, HB)) for g in h}


def closed(s, w):
    return all(block(x | (z << w)) % (1 << w) in s for x in s for z in range(16)) and all(x % 2 == 0 for x in s)


C2 = family(2)
rows = {int(v) for v in re.findall(r'\d+', full[full.index('def lockRows'):].split('[', 1)[1].split(']', 1)[0])}
assert len(C2) == 26 and closed(C2, 27) and closed(rows, 27)
assert rows == C2 | {107551026} and {block(x | (z << 27)) % (1 << 27) for x in rows for z in range(16)} == C2
print('lockRows is C_2 (26 prefixes at width 27) with the entry prefix 107551026, and one block leads into C_2')

# 5. The kit's wall (Rule30Ether.wallStates) at the white phase of 0111, and the research map's comparison.
src = (kit / 'lean/Ruliology/CellularAutomata/Rule30Ether.lean').read_text(encoding='utf-8')
body = src[src.index('def wallStates'):].split('\n\n', 1)[0]
walls = [(int(a), [v.strip() == 'true' for v in c.split(',')]) for a, c in re.findall(r'\((\d+), \[([^\]]*)\]\)', body)]
white = {sum(int(v) << i for i, v in enumerate(c)) for a, c in walls if a == 2}
assert len(walls) == 109 and white == family(0) | {4004} and closed(white, 13)
print('the kit wall at the white phase is C_0 with the one further state 4004, as the research map records')

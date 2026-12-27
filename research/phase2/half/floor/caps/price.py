"""All 2^18 parent words, no white-run assumption. Uses the literal Rule 30 table."""
from check import WAVE, child, edge, num, phases, require
from pathlib import Path


def dictionary():
    patches = set()
    for cap in (8, 9):
        _, _, _, s, ticks, _ = WAVE[cap]
        mass = 0
        for _ in range(ticks):
            for i in range(len(s)):
                raw = (s * 4)[i:i+18]
                r = raw[1:-1]
                mass += 28*int(r[0]) + 36*r.startswith('000000000') - 13
                patches.add((r, child(raw)))
            s = child(s[-1]+s+s[0])
        require(mass == 0, 'price is not sharp')
    for side in (slice(1, None), slice(None, -1)):
        require(len({(r[side], s[side]) for r, s in patches}) == len(patches) == 104,
                'phase ambiguity')
    return patches


def cycles(patches):
    graph = dict(patches)
    require(len(graph) == len(patches), 'ambiguous vertical successor')
    lengths = []
    while graph:
        start = v = next(iter(graph))
        length = 0
        while v in graph:
            v = graph.pop(v)
            length += 1
        require(v == start, 'open vertical path')
        lengths.append(length)
    return sorted(lengths)


def verify():
    k, m, *v = map(int, Path(__file__).with_name('nine.txt').read_text().split())
    require((k, m) == (60, 1) and len(v) == 3*65536 and min(v) >= 0, 'dimensions')
    a, b = v[:65536], v[65536:]
    require(max(a) == 3734 and max(b) == 4890, 'boundary')
    good = dictionary()
    require(cycles(good) == [4]*7 + [38]*2, 'wrong joint periods')
    require(cycles(phases(8)) == [4]*7, 'wrong ether period')
    require(cycles(phases(9)) == [38]*2, 'wrong wave period')
    ids = {edge(r, s) for r, s in good}
    seen = set()
    for i in range(2**18):
        raw = format(i, '018b')
        r, s = raw[1:-1], child(raw)
        bad = (r, s) not in good
        require(bad == (edge(r, s) not in ids), 'mask mismatch')
        lhs = k*13 + m*bad + a[num(r)] + b[edge(r[:-1], s[:-1])]
        rhs = k*(28*int(r[0]) + 36*r.startswith('000000000')) + a[num(s)] + b[edge(r[1:], s[1:])]
        require(lhs <= rhs, f'violation at {raw}')
        if not bad:
            require(lhs == rhs, 'slack on a wave')
            seen.add((r, s))
    require(seen == good, 'missing phase')
    print('262144/262144 words, 104 phases, 780 KN + D <= 1680 B + 2160 Z9 + 3734 K + 4890 N')


if __name__ == '__main__':
    verify()

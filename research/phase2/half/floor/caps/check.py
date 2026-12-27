"""Replay the four integer certificates, separately from the search. Python 3.10+."""
from pathlib import Path

# Maximum allowed white run, two-row patch width, numerator, denominator,
# first row west to east, ticks and west shift until the first translated return.
WAVE = {
    5: (6, 12, 25, '1100000100101000111110110', 1, 10),
    7: (10, 13, 28, '1000000', 4, 0),
    8: (14, 13, 28, '1000000', 4, 0),
    9: (12, 17, 38, '10010000000001010001000001100100100101', 2, 14),
}


def require(b, why):
    if not b:
        raise ValueError(why)


def child(raw):
    """Discard both exterior cells. Direct truth table in west-to-east order."""
    return ''.join('01111000'[int(raw[i:i + 3], 2)] for i in range(len(raw) - 2))


def turn(s, i):
    return s[i:] + s[:i]


def phases(cap):
    w, p, q, s, ticks, delta = WAVE[cap]
    first = s
    rows = []
    for _ in range(ticks):
        rows.append(s)
        s = child(s[-1] + s + s[0])
    require(s == turn(first, delta), 'wrong displacement')
    require(q * sum(row.count('1') for row in rows) == p * len(first) * ticks, 'mass')
    require(all('0' * (cap + 1) not in row * 2 for row in rows), 'cap')
    require(cap in (7, 8) or any('0' * cap in row * 2 for row in rows), 'unused cap')
    out = set()
    for s in rows:
        for i in range(len(s)):
            raw = (s * (w + 2))[i:i + w + 2]
            out.add((raw[1:-1], child(raw)))
    for side in (slice(1, None), slice(None, -1)):
        overlaps = {(r[side], s[side]) for r, s in out}
        require(len(overlaps) == len(out) == len(first) * ticks, 'ambiguous phase')
    return out


def num(s):
    return int(s[::-1], 2)


def edge(r, s):
    return 4 * num(r) + 2 * int(s[-1]) + int(s[0])


def tables(cap):
    lines = Path(__file__).with_name(f'cap{cap}.txt').read_text().splitlines()
    k, m = map(int, lines[0].split())
    vals = [int(x) for line in lines[1:] for x in line.split()]
    n = 2 ** WAVE[cap][0]
    require(k > 0 and m > 0 and len(vals) == 3*n and min(vals) >= 0, 'table shape')
    return k, m, vals[:n], vals[n:]


def check(cap):
    w, p, q, *_ = WAVE[cap]
    k, m, a, b = tables(cap)
    good = phases(cap)
    ids = {edge(r, s) for r, s in good}
    seen = set()
    count = 0
    for x in range(2 ** (w + 2)):
        raw = format(x, f'0{w+2}b')
        r, s = raw[1:-1], child(raw)
        if '0' * (cap + 1) in r or '0' * (cap + 1) in s:
            continue
        count += 1
        bad = (r, s) not in good
        require(bad == (edge(r, s) not in ids), 'mask collision')
        lhs = k*p + m*bad + a[num(r)] + b[edge(r[:-1], s[:-1])]
        rhs = k*q*int(r[0]) + a[num(s)] + b[edge(r[1:], s[1:])]
        require(lhs <= rhs, f'failed at cap {cap} on {raw}')
        if not bad:
            require(lhs == rhs, 'slack on an extremiser')
            seen.add((r, s))
    require(seen == good, 'missing wave')
    print(f'cap {cap}, {p}/{q}, {count}/{2**(w+2)} allowed, {len(good)} phases, '
          f'k={k} m={m} T={max(a)} U={max(b)}')


if __name__ == '__main__':
    for limit in WAVE:
        check(limit)

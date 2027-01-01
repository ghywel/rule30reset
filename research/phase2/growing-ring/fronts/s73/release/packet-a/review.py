"""Independent checks of the statements in S73 packet a. Only the Python standard library."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import re
import json

locks = ('1000111100', '1000111010')


def packet(root):
    z = root / "s73/S73-packet-a.zip"
    assert sha256(z.read_bytes()).hexdigest() == 'f17d15461f76999ff3b2529e21b90fd1425ffaf394ed20a1a3cf1117353baba6'
    with ZipFile(z) as f:
        prefix = 'S73-packet-a/'
        def read(file):
            return f.read(prefix + file)
        manifest = {s[68:]: s[:64] for s in read('SHA256SUMS').decode().splitlines()}
        assert len(manifest) == 37
        assert {prefix + k for k in [*manifest, 'SHA256SUMS']} == {m for m in f.namelist() if not m.endswith('/')}
        for path, digest in manifest.items():
            assert sha256(read(path)).hexdigest() == digest
        pins = json.loads(read('packet/pins.json'))
        for key, digest in pins['files'].items():
            assert manifest['packet/' + key] == digest
        print('sealed files', len(manifest), 'pins', len(pins['files']))
        essay = read('build/essay-draft.md').decode()
        moves = essay.split('most = Join[Transpose[{Range[50], {')[1].split('];')[0]
        values = list(map(int, re.findall('[0-9]+', moves)))
        table = dict(enumerate(values[:50], 1))
        table.update(zip(values[50::2], values[51::2]))
        assert len(table) == 56
        for line in (root / 'speed.txt').read_text().splitlines():
            _, t, _, _, d, _, _, row = line.split()
            t, d = int(t), int(d)
            assert d == table.pop(t) and row[:10] not in locks
            assert len(row) == t + d and row[:2] != '01'
            for _ in range(t):
                row = child(row)
            assert row == '01' * (d // 2)
        assert not table
        print('plotted SAT witnesses', 56)
        bound = essay.split('atBound = IntegerDigits[FromDigits["')[1].split('"')[0]
        w = bound + '01' * 64
        for tick in range(47):
            if tick % 4 == 2:
                q = min(2*tick+4, 94)
                assert w[:q] == '01'*(q//2) and w[q:q+2] != '01'
            w = child(w)
        print('112-bit example reaches 2t+4 at t=2,6,...,42 and 94 at t=46')


def child(w):
    return ''.join(str(int((a == '1') != ('1' in (b, c)))) for a, b, c in zip('1'+w, w, w[1:]))


def past(s):
    a, b = max(s) % 2, (max(s)+1) % 2
    pts = set()
    for i in range(max(s), min(s)-5, -1):
        c = (i % 2) ^ (i in s) ^ (a | b)
        if c != (i-1) % 2:
            pts.add(i-1)
        b, a = a, c
    return pts


def entry(s):
    p = min(s) // 2 * 2
    first = limit = None
    for t in range(220):
        left = min(s) // 2 * 2
        word = ''.join(str((i % 2) ^ (i in s)) for i in range(left, left + 10))
        if word in locks and first is None:
            first = t
        if min(s) < p-2*t-4 and limit is None:
            limit = t
        if first is not None and limit is not None:
            return first, limit
        s = past(s)
    raise AssertionError('no entry')


def thresholds():
    print("pair 1 and 13",entry({1, 13}))
    assert entry({1, 13}) == (19, 22)
    for s in range(2):
        a = entry({s})[0]
        b = [d for d in range(1, 41) if entry({s, s+d})[0] != a]
        print('first site', s, 'alone', a, 'last distance changing entry through 40', max(b))
    print('worst cases', [entry(set(p))[0] for p in ([1], [1,13], [1,3,8], [1,10,39,61], [1,8,17,54,135])])


def seed():
    # Starts 0,...,599, reading the endpoint up to 600. Same half-open intervals as the essay.
    rows = [1 << 600]
    for _ in range(600):
        x = rows[-1]
        rows.append((x << 1) ^ (x | (x >> 1)))
    def read(t, c):
        w = rows[t] >> (c+1)
        m = 0
        while w & 3 == 2:
            m += 2
            w >>= 2
        return m, format(w & 1023, '010b')[::-1]
    cases = longest = 0
    above = Counter()
    for t in range(600):
        w = rows[t]
        while w:
            c = (w & -w).bit_length() - 1
            w &= w-1
            a, front = read(t, c)
            for j in range(t, 600):
                if not (rows[j] >> c) & 1:
                    break
                cases += 1
                longest = max(longest, j+1-t)
                if read(j+1, c)[0] > a+2*(j+1-t)+4:
                    above[front] += 1
    assert cases == 371834 and above == dict(zip(locks, [3,1]))
    print('seed', cases, 'cases, longest', longest, 'above', dict(above))


def tails():
    winning = []
    for n in range(1024):
        label = format(n, '010b')
        row = int(label[::-1]*210, 2)
        cb = int('10'*1050, 2)
        positions = []
        for tick in range(801):
            if tick in [0, 200, 400, 800]:
                w = row ^ cb
                if w == 0:
                    break
                q = ((w & -w).bit_length()-1) & ~1
                if tick == 0 and format((row >> q) & 1023, '010b')[::-1] in locks:
                    break
                assert q <= tick + 10
                positions.append(q)
            row = (row << 1 | 1) ^ (row | row >> 1)
        if positions and positions[2] > positions[1]+200:
            winning.append((label,positions))
    print('period-10 words over one on [200,400]', len(winning), 'example', winning[0])
    assert len(winning) == 11 and winning[0] == ('0010001101', [0,198,400,798])
    assert ('1000100100', [0,200,404,800]) in winning



def sweep(n=1500):
    # All sites, runs clipped to ticks 0..1499, compare prefixes ending on a black tick.
    age = Counter()
    head = {}
    hits = Counter()
    seen = Counter()
    for t in range(n):
        if t == 0:
            row = 1 << n
        else:
            row = (row << 1) ^ (row | (row >> 1))
        def read(pos):
            w = row >> (pos+1)
            m = 0
            while w & 3 == 2:
                m += 2
                w >>= 2
            return m, format(w & 1023, '010b')[::-1] in locks
        active = Counter()
        w = row
        while w:
            c = (w & -w).bit_length() - 1
            w &= w-1
            active[c] = age[c]+1
            if active[c] == 1:
                head[c] = read(c)
                hits[c] = 0
                continue
            m, locked = head[c]
            if active[c] == 6:
                seen['runs'] += 1
                seen['locked'] += locked
            if not locked and read(c)[0] == m + 2*(active[c]-1) + 4:
                hits[c] += 1
            if active[c] >= 6:
                seen['hits'] += hits[c]
                hits[c] = 0
        age = active
    print('all sites over ticks 0..1499', dict(seen))
    assert seen == dict(runs=17867, locked=40, hits=15)

if __name__ == '__main__':
    packet(Path(__file__).resolve().parents[3])
    thresholds()
    seed()
    tails()
    sweep()

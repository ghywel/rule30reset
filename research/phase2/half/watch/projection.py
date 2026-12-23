"""Join measured heights to the frozen R390 projection, with no effect on the tally."""
import csv
import json
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
STEP = 65536
SCALE = 64 * 757  # I is in units of 1/64 and assumed front speed is 757/1000.
END = 363114804418
# First height with the new sign of I(floor(757N/1000)).
TURNS = (1547023226, 1994415018, 230277462229)
PEAKS = (657348932, 1756634701, 150088630361, 355400817300)


@lru_cache(maxsize=1)
def curve():
    path = HERE / 'curve.csv'
    if not path.exists():
        path = HERE.parent / 'thirds' / 'curve.csv'
    with path.open() as f:
        points = [(int(r['rows']), int(r['black_minus_white_rounded'])) for r in csv.DictReader(f)]
    by_height = dict(points)
    if (points[0] != (0, 0) or points[-1][0] != END or
            sorted(by_height) != [n for n, _ in points] or
            any(n not in by_height for n in TURNS + PEAKS)):
        raise ValueError('Unexpected R390 curve')
    return points


class Blocks:
    """Read only the already reached prefix of the optional R390 scan, once."""
    def __init__(self, path):
        self.path = path
        self.offset = 0
        self.rows = [(0, 0, 0)]

    def extend(self, n):
        count = (n * 757 // 1000 + STEP - 1) // STEP
        if len(self.rows) > count:
            return
        with self.path.open('rb') as f:
            if self.offset:
                f.seek(self.offset)
            elif f.readline().strip() != b'w,M,I,low,high':
                raise ValueError('Unknown western scan')
            for _ in range(len(self.rows), count + 1):
                w, m, i, lo, hi = map(int, f.readline().split(b','))
                change = i - self.rows[-1][0]
                if (w != STEP * len(self.rows) or not lo <= m <= hi or
                        not lo * STEP <= change <= hi * STEP):
                    raise ValueError('Incomplete western scan')
                self.rows.append((i, lo, hi))
                self.offset = f.tell()

    def estimate(self, n):
        # R390 error.py, at this exact *row* rather than the nearest plotted sample.
        # I and the bounds on its first differences are in units of 1/64.
        w = n * 757 // 1000
        if not w:
            return 0, 0
        k = (w + STEP - 1) // STEP
        left = w - (k - 1) * STEP
        right = STEP - left
        i0 = self.rows[k - 1][0]
        i, lo, hi = self.rows[k]
        low = max(i0 + left * lo, i - right * hi) * 1000 // SCALE
        high = -(-min(i0 + left * hi, i - right * lo) * 1000 // SCALE)
        return (low + high) // 2, (high - low + 1) // 2


# The optional 214 MiB raw scan is in scratch, never copied to the repository or browser.
_blocks = Blocks(HERE.parent / 'thirds-r385' / 'last.csv')


def series(state, windows, blocks=_blocks):
    n, d = state['n'], state['d']
    points = curve()
    # A full set of windows close to the live edge, a bounded sample earlier.
    stride = max(1, (len(windows) + 4095) // 4096)
    measured = [(w['n'], w['d']) for w in windows[:-1024:stride] + windows[-1024:] if w['n'] < n]
    if n:
        measured.append((n, d))
    precise = True
    try:
        blocks.extend(min(n, END))
    except (OSError, ValueError):
        precise = False

    def comparison(t):
        if t > END:
            return None, None
        if precise:
            return blocks.estimate(t)
        # The portable curve provides an approximate overlay without the scratch scan.
        j = bisect_left(points, (t,))
        if points[j][0] == t:
            return points[j][1], 0
        a, b = points[j-1]
        c, e = points[j]
        return b + (e-b)*(t-a)//(c-a), None

    return dict(now=n, measured=[[t, x, *comparison(t)] for t, x in measured],
                curve=points, turns=TURNS, peaks=PEAKS, precise=precise)


@lru_cache(maxsize=1)
def template():
    return (HERE / 'projection.html').read_text(encoding='utf-8')


def panel(state, windows):
    # Keep the counts, events and CSVs available if a forecast file is unavailable.
    try:
        payload = json.dumps(series(state, windows), separators=(',', ':'), allow_nan=False)
        return template().replace('/*DATA*/', payload)
    except (OSError, ValueError, IndexError, KeyError, TypeError, csv.Error):
        return '<p>Western projection unavailable. The measured census continues below.</p>'

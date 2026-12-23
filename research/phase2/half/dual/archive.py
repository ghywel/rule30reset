"""Scan a frozen prefix of the live R373 census without locking out its writer."""
import hashlib
import json
from pathlib import Path
import sqlite3
import sys
import zlib

import numpy as np


def replay(path, limit):
    con = sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro', uri=True)
    state = json.loads(con.execute('SELECT state FROM checkpoints WHERE n=?', (limit,)).fetchone()[0])
    digest = hashlib.sha256()
    n = d = switches = 0
    targets = [2**20, 3**13]
    first = [None, None]
    best = [limit**2, limit**2]
    places = [[], []]
    print('height D abs(D)/N restart digest')
    while n < limit:
        blocks = con.execute('SELECT last_n,counts FROM batches WHERE last_n>? AND last_n<=? '
                             'ORDER BY last_n LIMIT 8', (n, limit)).fetchall()
        assert blocks
        for end, blob in blocks:
            raw = zlib.decompress(blob)
            digest.update(raw)
            b = np.frombuffer(raw, dtype='<i8')
            assert end == n+len(b)
            heights = np.arange(n+1, end+1, dtype=np.int64)
            lead = d + (2*b-(2*heights-1)).cumsum()
            if n:
                switches += int((d < 0) != (lead[0] < 0))
            switches += int(np.count_nonzero((lead[1:] < 0) != (lead[:-1] < 0)))
            for i in (0, 1):
                start = max(n+1, 2)
                start += (i-start) % 2
                if start > end:
                    continue
                y = -(lead[start-n-1::2] + i)//2
                if first[i] is None:
                    ix = np.flatnonzero(y % targets[i] == 0)
                    if len(ix):
                        first[i] = (start//2 + int(ix[0]), int(y[ix[0]]))
                z = np.abs(y)
                if z.min() < best[i]:
                    best[i], places[i] = int(z.min()), []
                if z.min() == best[i]:
                    places[i].extend((start//2 + int(j), int(y[j])) for j in np.flatnonzero(z == best[i]))
            n, d = end, int(lead[-1])
            if n in (16777216, 656786944, 779118336, limit):
                rec = json.loads(con.execute('SELECT state FROM checkpoints WHERE n=?', (n,)).fetchone()[0])
                assert d == rec['d']
                print(n, d, round(abs(d)/n, 6), rec['sha256'])
            if n == 779118336:
                assert digest.hexdigest() == 'ba7161bc0f65616d1eca962af9fb45169f36b23d770cd79980c6ec22ec10168d'
    con.close()
    assert n == limit and d == state['d'] and switches == state['crosses']
    assert min(best) > 0 and state['ties'] == 0
    print('switches', switches, 'closest (m, signed residual) for m>=1', places)
    for modulus, hit in zip(targets, first):
        print('modulus', modulus, 'first hit (m, residual)', hit)
    print('raw count SHA-256', digest.hexdigest())


if __name__ == '__main__':
    replay(sys.argv[1], 874110976)

"""Replay every exclusion in the short-period census using the independent physical code."""
import gzip
from physical import inspect


def records():
    claims = {}
    for name in ('primitive.txt.gz','pairs.txt','deep.txt','focus.txt.gz','census.txt',
                 'sparselift.txt.gz','tops.txt','high.txt.gz','sparse-top.txt.gz'):
        with (gzip.open if name.endswith('.gz') else open)('data/'+name, 'rt') as f:
            for line in f:
                w, *counts = line.split()
                if counts[-1] == '0:0' and 2 <= len(w) <= 18 and (w+w).find(w,1)==len(w):
                    if w in claims:
                        assert claims[w] == counts
                    claims[w] = counts
    return claims


def replay():
    n, levels, vertices = 0, 0, 0
    for w, counts in sorted(records().items(),key=lambda z:(len(z[0]),z[0])):
        clock = list(map(int, w[-1]+w[:-1]))
        keep = [(i,0) for i in range(len(clock))]
        for width, value in enumerate(counts,1):
            rows = [(i,2*r+b) for i,r in keep for b in (0,1)]
            keep, bad, _ = inspect(clock, width, rows)
            assert value == f'{len(keep)}:{bad}', (w,width)
            levels += 1
            vertices += len(rows)
        assert not keep
        n += 1
        if n % 100 == 0:
            print(n, levels, vertices, flush=True)
    print('Verified', n, 'words,',levels,'widths,',vertices,'candidate vertices')


if __name__ == '__main__':
    replay()

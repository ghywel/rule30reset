"""First centre effects of individual edits at genesis. Standard Python only.

Bit k at tick t represents site k-t. Start each edited experiment fresh.
The interventions are made in unrestricted Rule 30, with no external driver.
"""
import argparse

def step(row):
    return (row << 2) ^ ((row << 1) | row)

def seed(limit):
    rows = [1]
    for _ in range(limit):
        rows.append(step(rows[-1]))
    return rows

def cell(row, t, j):
    return 0 if t+j < 0 else (row >> (t+j)) & 1

def first_error(rows, j):
    x = 1 | (1 << j)
    for t, actual in enumerate(rows):
        if (x ^ actual) & (1 << t):
            assert 0 < t and cell(rows[t-1],t-1,0)==0
            return t
        x = step(x)
    return None

def record(rows,t,d):
    bits = [cell(rows[t],t,1)]
    for k in range(1,d+1):
        bits.append(cell(rows[t-k+1],t-k+1,-k))
    return ''.join(map(str,bits))

def panel(rows):
    for t,u,i,j,k,d in [(3,28,4,4,13,5),(12,382,5,6,62,6)]:
        v,w = t+i,u+i
        assert first_error(rows,j) == v+1 and first_error(rows,k) == w+1
        centre = lambda s: ''.join(str(cell(rows[h],h,0)) for h in range(s,s+i+2))
        west = lambda s: ''.join(str(cell(rows[h],h,-1)) for h in range(s,s+i))
        assert centre(t)==centre(u) and west(t)==west(u)
        r,s = record(rows,v,d),record(rows,w,d)
        assert all(a!=b for a,b in zip(r,s))
        print(f'windows {t},{u}, C {centre(t)}, prior W {west(t)}, records {r}/{s}')
        print(f'edits +{j}, +{k} first change centre at {v+1}, {w+1}')

if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--limit',type=int,default=512,help='last tick (at least 388)')
    n=ap.parse_args().limit
    assert n>=388
    rows=seed(n)
    panel(rows)
    hit={}
    for j in range(1,n+1):
        err=first_error(rows,j)
        if err is not None: hit.setdefault(err-1,j)
    print(f'{len(hit)} distinct white dates below {n} certified open at full memory by a single edit')
    print('latest', sorted(hit.items())[-5:])

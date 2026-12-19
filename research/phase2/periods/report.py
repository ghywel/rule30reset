"""Regenerate the tables from the frozen counts. No search or Lean dependency."""
import csv
import gzip
from collections import Counter, defaultdict
from pathlib import Path
from clocks import necklaces, pairs
from shortlist import clocks
from physical import CASES

DATA = Path(__file__).resolve().parent / 'data'
OLD = {(1,7),(2,6),(6,2),(7,1),(8,2),(8,4)}


def records(name):
    path = DATA / name
    with (gzip.open if name.endswith('.gz') else open)(path, 'rt') as f:
        for line in f:
            w,*r = line.split()
            assert r and '0:0' not in r[:-1]
            yield w,r


def save(name, fields, rows):
    with open(DATA/name, 'w', newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(fields.split())
        writer.writerows(rows)


def topwords():
    totals = Counter()
    for w,r in records('sparselift.txt.gz'):
        k = w.count('0')
        if r[-1]!='0:0' and totals[k]<200:
            totals[k]+=1
            yield w


def main():
    primitive = [w for n in range(2,19) for w in necklaces(n)]
    assert list(w for w,_ in records('primitive.txt.gz')) == primitive
    # Partition the 2^p words by their least period. Constants contribute two.
    sizes = Counter(map(len,primitive))
    for p in sizes:
        assert 2 + sum(d*sizes[d] for d in range(2,p+1) if p%d==0)==2**p
    assert list(w for w,_ in records('pairs.txt')) == list(pairs())
    assert list(w for w,_ in records('tops.txt')) == list(topwords())
    sparse = sorted(set(clocks()), key=lambda z:(z[0],-len(z[1]),z[1]))
    assert [w for _,w in sparse]==[w for w,_ in records('sparselift.txt.gz')]

    # Retain the longest trace. A second run must agree at every shared width.
    best = {}
    origin = {}
    for file in ('primitive.txt.gz','census.txt','pairs.txt','deep.txt','focus.txt.gz',
                 'sparselift.txt.gz','tops.txt','high.txt.gz','sparse-top.txt.gz'):
        for w,r in records(file):
            old = best.get(w,[])
            n = min(len(old),len(r))
            assert r[:n] == old[:n]
            if len(r)>len(old):
                best[w], origin[w] = r,file
    def excluded(w):
        return best[w][-1]=='0:0'

    for file,total in [('recurrent.csv',972),('recurrent20.csv',2),('physical.csv',224)]:
        with open(DATA/file) as f:
            rows=list(csv.DictReader(f))
        assert len(rows)==total
        for row in rows:
            w = row.get('word') or '1'*int(row['b'])+'0'*int(row['q'])
            w = '0'*w.count('0')+'1'*w.count('1')
            idx=int(row['width'])-1
            expected = best[w][min(idx,len(best[w])-1)]
            assert expected==row['variable_vertices']+':'+row['variable_components']

    table=[]
    for w in pairs():
        b,q=w.count('1'),w.count('0')
        code = 'earlier' if (b,q) in OLD else 'this study' if (b,q) in CASES else 'unresolved'
        assert (code!='unresolved') == excluded(w)
        table.append([b,q,len(w),code,len(best[w]),best[w][-1].split(':')[0]])
    save('two-runs.csv','black white period exclusion strip_width variable_vertices',table)

    short=[w for w in primitive if excluded(w)]
    found=Counter(map(len,short))
    save('exclusions.csv','period word first_successful_width trace',
         ((len(w),w,len(best[w]),origin[w]) for w in short))
    save('periods.csv','period primitive excluded unresolved',
         ((p,sizes[p],found[p],sizes[p]-found[p]) for p in sorted(sizes)))
    with open(DATA/'unresolved.txt','w') as f:
        for w in primitive:
            if not excluded(w):
                print(w,file=f)
    print(len(primitive),'primitive,',len(short),'excluded,',len(primitive)-len(short),'unresolved')

    top = defaultdict(list)
    total = Counter()
    left = Counter()
    for k,w in sparse:
        total[k]+=1
        if excluded(w):
            continue
        left[k]+=1
        if not top[k] or len(w)==len(top[k][0]):
            top[k].append(w)
    save('sparse.csv','whites relay_candidates unresolved max_unresolved at_maximum',
         ((k,total[k],left[k],len(top[k][0]),len(top[k])) for k in sorted(total)))
    save('extremes.csv','whites period cyclic_black_run_lengths_after_whites width variable_vertices',
         ((k,len(w),' '.join(str(len(r)) for r in w[1:].split('0')),
           len(best[w]),best[w][-1].split(':')[0]) for k in sorted(top) for w in top[k]))
    print(sum(total.values()),'sparse,',sum(left.values()),'unresolved')


if __name__=='__main__':
    main()

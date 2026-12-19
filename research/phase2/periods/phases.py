"""Which white phases can still carry changes? Input is chronological, 0 white."""
import argparse
import csv
from collections import Counter
from report import DATA,records,save
from sparse import relay


def prefix_bounds(p):
    # Bounds for segments ending on a white mismatch, not whole periods.
    bounds=[0,9,23,48,82]
    while bounds[-1]<p:
        d=bounds[-1]
        bounds.append(d+(13*(d//4+1)+10)//2)
    return bounds


def endpoints(w):
    """Possible phases of a lag-p mismatch. Keep a superset of the true set."""
    p=len(w)
    dates=[i for i,c in enumerate(w) if c=='0']
    bounds=prefix_bounds(p)
    for j,v in enumerate(dates):
        d=0
        for k in range(1,len(dates)+1):
            # d = distance from an earlier white to v. Immediately before
            # that white is a run of r black ticks.
            idx=(j-k+1)%len(dates)
            size=(dates[idx]-dates[idx-1])%p or p
            r=size-1
            if r>=relay(d) or 2*r>=13*(d//4+1)+9:
                break
            d+=size
            if k<len(bounds) and d>bounds[k]:
                break
        else:
            yield v


def classify():
    def group(words):
        counts=Counter()
        for w in words:
            i=len(list(endpoints(w)))
            counts[(len(w),i)]+=1
        return counts
    remaining=DATA.joinpath('unresolved.txt').read_text().split()
    c=group(remaining)
    rows=[]
    for p in sorted(set(map(len,remaining))):
        rows.append((p,c[p,0],c[p,1],sum(n for (l,i),n in c.items() if l==p and i>=2)))
    save('phases.csv','period no_phase one_phase multiple',rows)
    print('Short words',tuple(map(sum,zip(*(r[1:] for r in rows)))))
    rejected=set()
    for file in ('sparselift.txt.gz','tops.txt','high.txt.gz','sparse-top.txt.gz',
                 'pairs.txt','deep.txt','focus.txt.gz','primitive.txt.gz','census.txt'):
        rejected.update(w for w,r in records(file) if r[-1]=='0:0')
    sparse=[w for w,_ in records('sparselift.txt.gz') if w not in rejected]
    bands=Counter((w.count('0'),min(2,len(list(endpoints(w))))) for w in sparse)
    save('phase-sparse.csv','whites no_phase one_phase multiple',
         ((k,bands[k,0],bands[k,1],bands[k,2]) for k in range(1,5)))
    print('Sparse words',tuple(sum(bands[k,n] for k in range(1,5)) for n in range(3)))


def inspect(w):
    if not w or set(w)-set('01'):
        raise ValueError('Supply a finite binary word in time order.')
    p=(w+w).find(w,1)
    w=w[:p]
    rotation=min(w[i:]+w[:i] for i in range(p))
    print('Primitive cycle',w,'of length',p,'with',w.count('0'),'white ticks')
    if p==1:
        print('Excluded by the kit constant-column theorem.')
        return
    with open(DATA/'exclusions.csv') as f:
        for row in csv.DictReader(f):
            if rotation==row['word']:
                print('Excluded by the short census at width',row['first_successful_width'])
                return
    if '10' not in rotation:
        with open(DATA/'two-runs.csv') as f:
            item=next((r for r in csv.DictReader(f) if int(r['black'])==w.count('1')
                       and int(r['white'])==w.count('0')),None)
        if item is None:
            print('Excluded by the two-run classification.')
            return
        if item['exclusion']!='unresolved':
            print('Excluded by the two-run strip computation at width',item['strip_width'])
            return
    phases=list(endpoints(w))
    if not phases:
        print('Excluded. No white phase can support a mismatch.')
        return
    if w.count('0')==3 and p>47:
        print('Excluded by the three-white period bound.')
        return
    if w.count('0')==4 and p>80:
        print('Excluded by the computed four-white period bound.')
        return
    if p>18 and w.count('0')<=4:
        for name in ('sparselift.txt.gz','tops.txt','high.txt.gz','sparse-top.txt.gz'):
            for candidate,counts in records(name):
                if candidate==rotation and counts[-1]=='0:0':
                    print('Excluded by the sparse census at width',len(counts))
                    return
    print('White phases left by spacing, numbered from zero',*phases)
    # The kit's skeletons locate the sole free phase in these three cases.
    free = {'001':1,'0001':1,'0011':0}
    if rotation in free:
        start=(w+w).find(rotation)
        print('The kit skeleton narrows this to phase',(start+free[rotation])%p)
    if len(phases)==1 or rotation in free:
        print('Every positive period lag must give reversals through depth',9 if rotation=='011' else 2*p)
    if rotation=='01':
        print('Depth 6 also recurs at one fixed lag of 2 or 4 ticks.')
    if rotation in ('001','011'):
        print('At lag 3 the depth reaches',12 if rotation=='001' else 15)
    print('These tests alone do not decide the word.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word',nargs='?',help='omit to regenerate the phase tables')
    args=parser.parse_args()
    if args.word is None:
        classify()
    else:
        inspect(args.word)

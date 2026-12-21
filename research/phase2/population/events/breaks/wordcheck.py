"""Which side must interrupt during each word? A concrete east proves
possibility. Free exterior bits give a superset, sufficient for impossibility.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import csv
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from words import bits, direct, life


def witness(c, east, side):
    # Rebuild W, testing the incoming events at dates 2 through len(c)-2.
    a = []
    for i in range(len(c)-1):
        a.append(east & 1 if side == 'E' else c[i+1] ^ (c[i] | (east & 1)))
        if i>=2 and not (a[i-1] or a[i]):
            return False
        east = (east << 1) ^ (east | (east >> 1)) ^ c[i]
    return True


@lru_cache(None)
def layer(k, side, a, b, d, test):
    result = []
    for l in range(1<<k):
        nxt = []
        for r in range(2):
            y = l | (r<<k)
            z = (((y<<1)|a) ^ (y | (y>>1))) & ((1<<k)-1)
            ok = (l|z)&1 if side=='E' else (b ^ (a | (l&1))) | (d ^ (b | (z&1)))
            if ok or not test:
                nxt.append(z)
        result.append(tuple(nxt))
    return result


def free(c, k, side, first=1):
    state = range(1<<k)
    for i, (a,b,d) in enumerate(zip(c,c[1:],c[2:])):
        rel = layer(k, side, a,b,d, i>=first)
        state = {j for l in state for j in rel[l]}
        if not state:
            return False
    return True


def certificate(w, side):
    c = tuple(map(int, '00'+w+'0'))
    if side=='W' and '111' in w:
        return 'triple'
    if side=='E':
        a=life(w)
        if any(k%2 and j==1 for k,j in zip(a,a[1:-1])):
            assert not free(c,2,side)
            return 'odd_then_one'
        if max(a)>=10:
            return 'ten'
    for v in range(128):
        if witness(c,v,side):
            return hex(v)
    for k in (4,6,8,10,12):
        if not free(c,k,side):
            return 'free'+str(k)
    # Wider concrete witnesses cover the remaining possible shapes.
    for v in range(128,1<<16):
        if witness(c,v,side):
            return hex(v)
    raise ValueError((w,side))


def flanked(a):
    return all(k in (1,2) for k in a) and all(x != y or i==len(a)-2 and x==1
                                             for i,(x,y) in enumerate(zip(a,a[1:])))


def main(path, target):
    strip = Path(path).read_bytes()
    l,c,r = [bits(strip,i) for i in (-1,0,1)]
    words = list(direct(c))
    totals = Counter(w for t,w in words if t)
    assert len(totals)==6066 and len(words)==130460
    rows = {}
    types, count, why = Counter(),Counter(),Counter()
    for w in sorted(totals, key=lambda z:(len(z),z)):
        a = life(w)
        left,right = (certificate(w,k) for k in 'WE')
        forced = ''.join(k for k,code in zip('WE',(left,right)) if not code.startswith('0x'))
        category = forced or ('quiet' if flanked(a) else 'either')
        why[left if left[0]!='0' else 'witness W'] += 1
        why[right if right[0]!='0' else 'witness E'] += 1
        types[category]+=1
        count[category]+=totals[w]
        rows[w] = (w,totals[w],category,left,right)
    with open(target,'w',newline='') as f:
        tab=csv.writer(f,lineterminator='\n')
        tab.writerow(['word','count','compulsory','avoid_W','avoid_E'])
        tab.writerows(rows.values())
    examples = {}
    for t,w in words:
        if t==0:
            continue
        category = rows[w][2]
        obs = ''.join(k for k,b in zip('WE',(l,r)) if '00' in b[t-1:t+len(w)])
        if category=='either': assert obs
        elif category!='quiet': assert set(category)<=set(obs)
        examples.setdefault((category,obs),(t,w))
    print('Noninitial complete seed words',sum(count.values()),'types',sum(types.values()))
    print('Certificates',sorted(why.items()))
    for cat in sorted(types):
        short = next(w for w,z in rows.items() if z[2]==cat)
        print(cat,types[cat],count[cat],'shortest',short,life(short))
    for side,idx in [('W',3),('E',4)]:
        extra = [w for w,z in rows.items() if z[idx].startswith('free')]
        print('Other forced',side,len(extra),'first 8',[life(w) for w in extra[:8]])
    for s,ex in sorted(examples.items()):
        print('First',*s,ex)
    for t,w in words:
        if t==0 or t in {652710,113274,731765,834088,410986,872539,589060}:
            print('Shape at',t, *rows[w])


if __name__=='__main__':
    main(*sys.argv[1:])

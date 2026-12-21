"""One pass over each selected trace. Dates refer to the incoming event."""
from collections import Counter
from itertools import groupby
from pathlib import Path
import hashlib
import re
import sys

def bits(strip, x):
    assert -32 <= x < 32
    byte, offset = divmod(32+x, 8)
    return strip[byte::8].translate(bytes(48+((j>>offset)&1) for j in range(256))).decode()

def life(w):
    assert w.endswith('0') and '00' not in w and w.startswith('1')
    return tuple(map(len, w[:-1].split('0')))

def scan(c):
    # The two virtual whites do not count as events. Require an actual trailing empty.
    return [(m.start(), m[1]) for m in re.finditer(r'(?=00((?:1+0)+)0)', '00'+c)]

def direct(c):
    # Independent four-state segmentation.
    b = None
    for t,v in enumerate(c):
        if v=='1' and b is None: b=t
        if t and v==c[t-1]=='0' and b is not None:
            yield b,c[b:t]
            b=None

def starts(c, w):
    return [m.start() for m in re.finditer('(?=0'+w+')','0'+c)]

def text(w):
    return ','.join(map(str,life(w)))

def track(strip):
    n=len(strip)//8
    c=bits(strip,0)
    words=scan(c)
    assert words==list(direct(c))
    h=Counter(w for _,w in words)
    lengths=Counter(map(len,(w for _,w in words)))
    nl=Counter(len(life(w)) for _,w in words)
    print("seed ticks 0..",n-1,"strip SHA256",hashlib.sha256(strip).hexdigest())
    print("complete, distinct, right fragment from first unused tick",len(words),len(h),c[words[-1][0]+len(words[-1][1]):])
    print("first ten",words[:10])
    print("length, types seen, all types, occurrences, iid expected (interior rate x N)")
    a,b=1,1
    for i in range(2,max(lengths)+1):
        print(i,sum(len(w)==i for w in h),a,lengths[i],round(n*a/2**(i+3),4))
        a,b=b,a+b
    print("number of lives",sorted(nl.items()))
    print("life counts",sorted(Counter(k for _,w in words for k in life(w)).items()))
    print("most frequent",h.most_common(16))
    for w in ['10','110','1010','1110','1101110','10110','110110','1110110']:
        z=[b for b,v in words if v==w]
        f=starts(c,w)
        box=Counter()
        for t in f:
            left=t<2 or c[t-2]=='0'
            if t+len(w)==n:continue
            right=c[t+len(w)]=='0'
            box[['inside','suffix','prefix','whole'][2*left+right]]+=1
        assert box['whole']==len(z)
        print("word",w,"whole",len(z),"first",z[:10],"pieces",len(f),dict(box))
    ws=[v for _,v in words]
    print("opening whole-word recurrences with and without identical gaps")
    for k in range(1,7):
        zz=[words[i][0] for i in range(1,len(ws)-k+1) if ws[i:i+k]==ws[:k]]
        end=words[k-1][0]+len(ws[k-1])+1
        zs=[t for t in zz if c[t:t+end]==c[:end]]
        print(k,end,len(zz),zz[:6],len(zs),zs[:6])
    print("longest, most lives, longest life")
    for key in [len,lambda w:len(life(w)),lambda w:max(life(w))]:
        best=max(key(w) for w in h)
        print(best,[(t,w,text(w)) for t,w in words if key(w)==best][:6])
    print("successive identical complete words, ignoring gap size")
    longest={}
    for w,g in groupby(words,key=lambda tw:tw[1]):
        runs=list(g)
        if w not in longest or len(runs)>len(longest[w]):longest[w]=runs
    for w,g in sorted(longest.items(),key=lambda kv:-len(kv[1]))[:7]:
        print(w,len(g),[t for t,v in g])
    for key in [lambda w:sum(i==1 for i in life(w)), lambda w:sum(i==2 for i in life(w))]:
        print('most lives of one size', max((key(w),t,text(w)) for t,w in words))
    print("longest consecutive equal lives within a word")
    for k in range(1,5):
        print(k,max((len(list(g)),-t,text(w)) for t,w in words for a,g in groupby(life(w)) if a==k))
    print("distinct neighbours, longest, most lives, exact 2,3s and first matches to centre 2,3 by eastward lag")
    hits={t for t,w in words if w=='1101110'}
    for x in range(-8,9):
        z=scan(bits(strip,x))
        a={t for t,w in z if w=='1101110'}
        print(x,len(z),max((len(w),t) for t,w in z),max(len(life(w)) for t,w in z),len(a),sorted(a)[:3],
              [(i,len(matches),min(matches)) for i in range(-9,10) if (matches:={t for t in hits if t+i in a})])
    print("centre copies one site east, positive lag means later")
    east=dict(scan(bits(strip,1)))
    for i in range(-4,5):
        kinds=Counter(); first={}
        for t,w in words:
            if east.get(t+i)==w:
                kinds[w]+=1
                first.setdefault(w,t)
        print(i,sum(kinds.values()),len(kinds),[(w,n,first[w]) for w,n in kinds.most_common(8)])

if __name__ == '__main__':
    track(Path(sys.argv[1]).read_bytes())

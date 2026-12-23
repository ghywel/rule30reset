"""Check the classifications, including phase extremes and signed contributions."""
from collections import Counter, defaultdict, namedtuple
import sys

def unequal(x):return x.chosen.bit_count()!=x.p//2
def light(x):return int(x.chosen.bit_count()<x.p//2)
def bit(x,t):return (x.b>>(t%x.p))&1
def choose(x,t):return (x.chosen>>(t%x.p))&1
def summary(title,d):
    a=[x for x in d if unequal(x)]
    j=[x for x in a if x.far==3]
    z=[x for x in d if x.delta==1]
    print(title,'drives',len(d),'short',sum(x.short for x in d) if d[0].short>=0 else '-',
          'light',sum(map(light,a)),'of',len(a))
    print('δ=1',len(z),'on 01',sum((bit(x,x.s-1),bit(x,x.s))==(0,1) for x in z),
          'any later',sum(x.post>0 for x in d),'odd',sum(x.post%2 for x in d))
    print('checkpoint before last black at distances 2,3,4',
          *[sum(getattr(x,field)<x.s for x in d) for field in ['T','early','deep']],
          'third mismatch',sum(x.wrong for x in d))
    print('J=3',sum(map(light,j)),len(j),'net',sum(2*light(x)-1 for x in j),
          'of',sum(2*light(x)-1 for x in a),'by k=1,2,3+ (light,all)',
          *[(sum(map(light,r)),len(r)) for r in
            ([x for x in j if min(3,x.s-x.T)==k] for k in [1,2,3])])
    print('always take zero at uniform phase, at actual T, then correct',
          sum(max(x.chosen.bit_count(),x.p-x.chosen.bit_count()) for x in a)/a[0].p,
          sum(light(x)^x.proj for x in a),sum(map(light,a)))
    return len(d),sum(map(light,a)),len(a)

def phases(d):
    by=defaultdict(list)
    for x in d:
        e=(x.entry>>x.rot)|(x.entry<<(16-x.rot))&65535
        by[e].append(x)
    assert all(min(g,key=lambda x:x.entry).rot==0 for g in by.values())
    groups=list(by.values())
    a=[g for g in groups if unequal(g[0])]
    print('classes by size',sorted(Counter(map(len,groups)).items()))
    print('short range',sum(all(x.short for x in g) for g in groups),
          sum(any(x.short for x in g) for g in groups),'of',len(groups))
    print('light range',sum(all(map(light,g)) for g in a),
          sum(any(map(light,g)) for g in a),'of',len(a))
    print('varying aligned phase, varying branch',sorted(Counter(
          (len({(x.s-x.rot)%16 for x in g})>1,len({x.short for x in g})>1)
          for g in groups).items()))

with open(sys.argv[1]) as f:
    X=namedtuple('X',f.readline())
    data=[X(*map(int,s.split())) for s in f]
assert len(data)==14186
for x in data:
    assert x.wrong==int(x.deep<x.early)
    assert (x.early<x.T)==(x.far==2)
    if x.far==3:
        t=x.T
        assert x.wrong and x.delta==1 and not x.post
        k=next(n for n in range(x.p) if bit(x,t+n))
        assert k and bit(x,t-1) and t+k==x.s
        assert choose(x,t-1) and choose(x,t+k+1)
        assert all(choose(x,t+i)==0 for i in range(k+1))
        assert x.chosen.bit_count()<=x.p-(x.b.bit_count()//2+k)
for x in data[:2]:print(x)
d=[x for x in data if x.mode==1]
mid=[x for x in d if 500<=x.gap<=8000]
assert summary('500..8000',mid)==(3232,1578,2576)
assert sum(x.short for x in mid)==1695
phases(mid)
assert summary('200..24000',d)==(9064,4487,7176)
phases(d)
canon=[x for x in d if not x.rot]
assert summary('smallest entry',canon)==(569,283,451)
assert sum(x.short for x in canon)==292
for n in (8,32,128,512,1500):
    v=[x for x in data if x.mode==2 and x.gap==n]
    w=[x for x in data if x.mode==3 and x.gap==n]
    assert len(v)==len(w)==512 and all(x.b==y.b for x,y in zip(v,w))
    print('P32',n,'light white/black, disagree',sum(map(light,v)),sum(map(light,w)),
          sum(x.chosen!=y.chosen for x,y in zip(v,w)))
assert summary('P32 fresh',v)==(512,298,512)

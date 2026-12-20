"""Independent suffix search. Run after zprofile with the pilot snapshots and K=17."""
import csv
import hashlib
import sys
from pathlib import Path

root = Path(sys.argv[2])
raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == '5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604'
old = 12582912
assert hashlib.sha256(raw[:4*old]).hexdigest() == '4b5feec1b531200b2727e9cd662e67771551dbae273e8d06ea31b201300c12d9'
c = raw[::4]

def rows(name):
    with (root / name).open() as f:
        for r in csv.DictReader(f, delimiter='\t'):
            yield {k: None if v=='censored' else int(v) for k,v in r.items()}

def primitive(w):
    # A shorter block that tiles w supplies a proper cyclic rotation equal to w.
    return (w+w).find(w,1)==len(w)

def earlier(a,k):
    """Every start of the length-k terminal word ending strictly before the end."""
    pattern = a[-k:]
    i = a.find(pattern,0,len(a)-1)
    while i!=-1:
        yield i
        i = a.find(pattern,i+1,len(a)-1)

for r in rows('snapshots.tsv'):
    n=r['N']
    h=r['max_bonus']
    p,t=r['p'],r['T']
    a=c[:n]
    assert r['min_T_plus_p']==t+p==n-h==r['max_excluded']+1
    # A single suffix absent earlier certifies all T+p below the reported frontier.
    assert a.find(a[-h-1:],0,n-1)==-1
    twins=list(earlier(a,h))
    assert len(twins)==r['ties'] and twins[-1]==t
    w=a[t:t+p]
    assert primitive(w) and (t==0 or a[t-1]!=w[-1])
    assert a[t+p:]==a[t:n-p]
    d=n
    while d<len(c) and c[d]==c[d-p]:
        d+=1
    assert r['first_black_after_snapshot']==(d if d<len(c) else None)

full=c
c=c[:old]
n=len(c)
direct={}
for i in earlier(c,17):
    p=n-i-17
    t=i
    while t and c[t-1]==c[t+p-1]:
        t-=1
    d=n
    while d<len(full) and full[d]==full[t+(d-t)%p]:
        d+=1
    direct[p]=(t,n-t-p,primitive(c[t:t+p]),d if d<len(full) else None)
saved={r['p']:(r['T'],r['bonus'],bool(r['primitive']),r['first_black_after_snapshot']) for r in rows('hard.tsv')}
assert direct==saved
print('All snapshot frontiers, tie counts, winning trials, first forced edits and',len(saved),'hard cases verified.')

# One more colour is determined exactly by the final row. No future
# neighbours are fabricated. Count all tight bounds by direct substring search.
cc,w,e=map(int,raw[-4:-1].decode())
last=w^(cc|e)
extended=full+str(last).encode()
n=len(extended)
h=0
while extended.find(extended[-h-1:],0,n-1)>=0:
    h+=1
print('Last row',cc,w,e,'gives C['+str(n-1)+'] =',last)
print('min T+p',n-h,'unique suffix',extended[-h-1:].decode())
winners=[]
for t in earlier(extended,h):
    p=n-t-h
    assert t==0 or extended[t-1]!=extended[t+p-1]
    assert primitive(extended[t:t+p])
    winners.append((t,p,extended[t+h:t+h+2].decode()))
assert (n-h,winners)==(12583146,[(350926,12232220,'00'),(6206134,6377012,'11'),(11545086,1038060,'10')])
print('T p next_two')
for trial in winners:
    print(*trial)

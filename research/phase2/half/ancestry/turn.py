"""Replay all archived counts from the founder through a fixed endpoint, read-only."""
from pathlib import Path
import json,sys,sqlite3,zlib
import numpy as np

db=sqlite3.connect(Path(sys.argv[1]).resolve().as_uri()+'?mode=ro',uri=True)
stop=int(sys.argv[2])
endpoints={n:json.loads(s)['d'] for n,s in db.execute(
    'select n,state from checkpoints where n<=? order by n',(stop,))}
assert stop in endpoints
best=height=d=n=0
ties=0
passes=[]
first=[]
while n<stop:
    # Release the read lock between small groups while the census continues.
    group=db.execute('select last_n,counts from batches where last_n>? and last_n<=? order by last_n limit 12',
                     (n,stop)).fetchall()
    assert group
    for end,compressed in group:
        b=np.frombuffer(zlib.decompress(compressed),'<i8')
        assert n+len(b)==end
        v=2*(b-np.arange(n,end,dtype=np.int64))-1
        v[0]+=d
        np.cumsum(v,out=v)
        if end in endpoints:assert int(v[-1])==endpoints[end]
        i=v.argmin()
        if int(v[i])<best:height,best=n+i+1,int(v[i])
        # For even heights, D divisible by 3^j evades the first j tests.
        assert not (n%2 or end%2)
        ids=None
        z=v[1::2]
        j=0
        while len(z):
            if j==len(passes):
                passes.append(0)
                first.append(n+2*(int(ids[0])+1) if j else n+2)
            passes[j]+=len(z)
            keep=np.flatnonzero((z%3==0)&(z!=0))
            if not len(keep):break
            z=z[keep]//3
            ids=keep if j==0 else ids[keep]
            j+=1
        d=int(v[-1]);n=end
        ties+=int(np.count_nonzero(v==0))
        if n>=656786944 and n in endpoints:print(n,d,height,best,d-best)
print('checked',len(endpoints),'checkpoints to',n,'ties',ties)
print('largest white lead',-best,'at',height,'shrinkage',d-best)
assert not ties and passes[0]==stop//2
print("j, even heights divisible by 3^j, first such height")
for j,count in enumerate(passes):print(j,count,first[j])
print(len(passes),0,"-")

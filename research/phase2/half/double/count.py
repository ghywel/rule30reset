"""Transfer the already committed R373 census to adjacent seed 11, in short reads."""
from pathlib import Path
import sqlite3, sys, json, zlib, hashlib
from collections import Counter
import numpy as np

db=sqlite3.connect(Path(sys.argv[1]).resolve().as_uri()+'?mode=ro',uri=True)
N=int(sys.argv[2])
receipt=db.execute('SELECT state FROM checkpoints WHERE n=?',(N,)).fetchone()
assert receipt
state=json.loads(receipt[0])
print('through',N,'restart digest',state['sha256'])
begin=D=last=0
x,z=1,3
hits=[]; ties=[];cross=[];closest=[];minabs=N*N
signs=Counter()
blocks=Counter()
digest=hashlib.sha256()
while begin<N:
    # Each statement finishes before any decompression, so no long reader transaction.
    chunk=db.execute('SELECT last_n,counts FROM batches WHERE last_n>? AND last_n<=? ORDER BY last_n LIMIT 8',(begin,N)).fetchall()
    assert chunk
    for end,blob in chunk:
        data=zlib.decompress(blob)
        digest.update(data)
        b=np.frombuffer(data,dtype='<u8').view('<i8')
        assert end-b.size==begin
        n=np.arange(begin+1,end+1,dtype=np.int64)
        odd=n&1
        single=2*b-(2*n-1)
        pair=2*(b+odd)-2*n
        assert np.all(pair==single+2*odd-1)
        # Direct row comparison through the first 32,768 rows. LSB is west.
        for j in range(begin,min(32768,end)):
            assert b[j-begin]==x.bit_count()
            assert (x|1)==x and z.bit_length()==2*j+2
            assert z == (x ^ ((j&1)<<(2*j))) | (1<<(2*j+1))
            assert 2*z.bit_count()-2*j-2==pair[j-begin]
            x=(x<<2)^((x<<1)|x)
            z=(z<<2)^((z<<1)|z)
        idx=np.flatnonzero(pair==0)
        hits.extend(n[idx].tolist())
        for v in n[idx]:blocks[int(v).bit_length()]+=1
        for v in (-1,1):
            for h in (0,1):
                signs[v,h]+=int(np.count_nonzero(single[h::2]==v))
        a=D+np.cumsum(single)
        c=last+np.cumsum(pair)
        assert np.array_equal(c,a+odd)
        assert np.all((a<0)==(c<0)) and np.all((a>0)==(c>0))
        ties.extend(n[c==0].tolist())
        changes=np.empty_like(c,dtype=bool)
        changes[0]=last!=0 and c[0]!=0 and (last<0)!=(c[0]<0)
        changes[1:]=((c[:-1]<0)!=(c[1:]<0))&(c[:-1]!=0)&(c[1:]!=0)
        cross.extend(n[changes].tolist())
        u=np.abs(c)
        if u.min()<minabs:
            closest=[]
            minabs=int(u.min())
        closest.extend((int(n[j]),int(c[j])) for j in np.flatnonzero(u==minabs))
        D,last=int(a[-1]),int(c[-1])
        begin=end
    if end>=N:break
assert begin==N and D==state['d'] and len(cross)==state['crosses']
assert cross==[n for n, in db.execute("select n from events where kind='cross' and n<=? order by n",(N,))]
db.close()
runs=[]
for n in hits:
    if runs and runs[-1][-1]+1==n:runs[-1].append(n)
    else:runs.append([n])
longest=max(map(len,runs))
print('raw count digest',digest.hexdigest())
print('terminal leads',D,last,'accumulated ties',ties,'closest',closest)
print('direct changes',len(cross),'first last',cross[0],cross[-1])
print('balanced individual rows',len(hits),'odd heights',sum(n%2 for n in hits))
print('first heights',hits[:24],'last heights',hits[-6:])
print('single margin, tick parity, frequency',sorted(signs.items()))
print('counts by bit length of height',sorted(blocks.items()))
print('run lengths',sorted(Counter(map(len,runs)).items()))
print('first consecutive',next((r for r in runs if len(r)>1),None))
print('first longest',next(r for r in runs if len(r)==longest))
print('largest gap',max((b-a,a,b) for a,b in zip(hits,hits[1:])))

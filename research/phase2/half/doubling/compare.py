"""Recheck the model against fixed endpoints of the two population archives."""
import csv
from hashlib import sha256
from pathlib import Path
import sqlite3
import sys
import zlib
import numpy as np

scan, bands, database = map(Path, sys.argv[1:])
assert sha256(scan.read_bytes()).hexdigest()=='ad83fbf4c5f9f9ef922855fc0bea613a03e9b560cc9db29dadec69d58ac5df7d'
model = {}
print('record width M I width/0.757 I/0.757')
for row in csv.DictReader(scan.open()):
    k = row['record']
    w,m,i = (int(row[x]) for x in ['width','M64','I64'])
    if k=='model':
        model[w] = i*1000/(64*757)
    if k in ('Ichange','paired','fork') or (k=='sample' and (w%100000000==0 or w==2**31)):
        print(k,w,m/64,i/64,round(w/.757),round(i/64/.757))
a = np.memmap(bands,'<u4','r').reshape(-1,4)
assert sha256(a).hexdigest()=='7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d'
b,cut,west,_=a.T
t=np.arange(0,len(a),256)
err=np.abs(cut[::256].astype('i8')-t*75685//100000)
ratio=(err-128)/np.maximum(1,np.ceil(np.sqrt(t)))
tail=(2*(b.astype('i8')-west)-(2*np.arange(len(a))+1)+cut).reshape(-1,256).sum(1).cumsum()
print('blocks, largest required k, at t, largest deviation, final tail, max abs tail/N')
print(len(t),ratio.max(),t[ratio.argmax()],err.max(),tail[-1],np.max(np.abs(tail/(t+256))))
ns=sorted([2**k for k in range(14,25)]+[424351,26123264,31079168,31722496])
total=n=0
h=sha256()
db=sqlite3.connect(database.resolve().as_uri()+'?mode=ro',uri=True)
print('rows, observed D, model rounded, difference/rows')
for end,q in db.execute('SELECT last_n,counts FROM batches ORDER BY last_n'):
    raw=zlib.decompress(q)
    v=np.frombuffer(raw,'<u8')
    assert n+len(v)==end
    while ns and ns[0]<=end:
        N=ns.pop(0)
        pred=model[N*757//1000]
        d=2*(total+int(v[:N-n].sum()))-N*N
        print(N,d,round(pred),round((d-pred)/N,4))
    h.update(raw if ns else raw[:(N-n)*8])
    if not ns:break
    total+=int(v.sum())
    n=end
db.close()
assert not ns and h.hexdigest()=='d8905b94648b22773c64df6249b7d04db485fb9c0a99b20638ff909d2523f61b'
print('SHA-256 of the first 31,722,496 counts as little-endian uint64',h.hexdigest())

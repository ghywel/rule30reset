"""Check the snapshots against SQLite and split consecutive intervals exactly."""
from pathlib import Path
import json,sys,sqlite3,subprocess,hashlib
db=sqlite3.connect(Path(sys.argv[1]).resolve().as_uri()+'?mode=ro',uri=True)
inputs=sorted(map(Path,sys.argv[3:]))
prev=None
print('height,lead,settled_width,west_per_32,gain_over_preceding_interval,west_at_earlier_cut,remainder,sha256')
for p in inputs:
    t=int(p.stem.split('-')[1])
    s=json.loads(db.execute('select state from checkpoints where n=?',(t,)).fetchone()[0])
    h=hashlib.sha256()
    with p.open('rb') as f:
        while data:=f.read(1<<20):h.update(data)
    assert h.hexdigest()==s['sha256']
    w,m=map(int,subprocess.check_output([sys.argv[2],p]).split())
    assert 0<=w<=2*t+1 and abs(m)<=32*w
    d=s['d']
    diff=q=r=''
    if prev:
        t0,d0,w0,m0=prev
        assert t>t0 and (t-t0)%32==0 and w>=w0
        diff=d-d0
        q=m0*((t-t0)//32)
        r=diff-q
    print(t,d,w,m,diff,q,r,h.hexdigest(),sep=',',flush=True)
    prev=t,d,w,m

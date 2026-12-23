"""Local, single-writer Rule 30 census. Python 3.9+, standard library only."""
from array import array
import csv
from datetime import datetime
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import signal
import sqlite3
import subprocess
import sys
import time
import zlib

import dashboard

if not __debug__ or sys.byteorder != 'little' or array('Q').itemsize != 8:
    raise SystemExit('Requires little-endian 64-bit words and Python assertions')
WINDOW = 65536
RADIUS = 100
BASE = 1 << 24
REF = '7e11f9943b1bb8f172aef7b0deeb70ba6b597aa06f9157a094300803e7fc257d'
HALT = False
WORKERS = min(10, os.cpu_count() or 1)

def stamp():
    return datetime.now().astimezone().isoformat(timespec='seconds')

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1<<20), b''):
            h.update(block)
    return h.hexdigest()

def atomic(path, text):
    tmp = path.with_suffix(path.suffix+'.tmp')
    tmp.write_text(text, encoding='utf-8')
    tmp.replace(path)

def connect(root):
    db = sqlite3.connect(str(root/'census.sqlite3'), timeout=30)
    db.execute('PRAGMA synchronous=FULL')
    db.execute('PRAGMA fullfsync=ON')
    db.executescript('''
        CREATE TABLE IF NOT EXISTS checkpoints(n INTEGER PRIMARY KEY, state TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS batches(last_n INTEGER PRIMARY KEY, counts BLOB NOT NULL);
        CREATE TABLE IF NOT EXISTS events(n INTEGER, kind TEXT, previous TEXT, d TEXT,
                                         PRIMARY KEY(n,kind));
        CREATE TABLE IF NOT EXISTS windows(n INTEGER PRIMARY KEY, d TEXT, even_n INTEGER,
                                           even_d TEXT, odd_n INTEGER, odd_d TEXT);
    ''')
    return db

def current(db):
    rec = db.execute('SELECT state FROM checkpoints ORDER BY n DESC LIMIT 1').fetchone()
    if rec:
        return json.loads(rec[0])
    return dict(n=0,d=0,crosses=0,near=0,ties=0,rate=0,best_even=None,best_odd=None,
                even=None,odd=None,checkpoint='',sha256='',when=stamp(),status='Starting')

def check_row(row, n):
    assert row.stat().st_size == 8*(n//32+1)
    with row.open('rb') as f:
        assert f.read(1)[0]&1
        f.seek(-8,2)
        assert int.from_bytes(f.read(8),'little')>>(2*n%64) == 1

def resume(root, db):
    s=current(db)
    if s['n']:
        row=root/s['checkpoint']
        check_row(row,s['n'])
        if sha(row)!=s['sha256']:
            raise RuntimeError('Row checksum mismatch. Previous snapshot retained.')
        assert db.execute('SELECT MAX(last_n) FROM batches').fetchone()[0]==s['n']
    return s

def observe(db,s,pop):
    n,d=s['n'],s['d']
    best=[s['best_even'],s['best_odd']]
    local=[s['even'],s['odd']]
    events,windows=[],[]
    for b in pop:
        assert 1<=b<=2*n+1
        prior=d
        d+=2*b-(2*n+1)
        n+=1
        p=n&1
        if (d<0<prior) or (prior<0<d):
            s['crosses']+=1
            events.append((n,'cross',str(prior),str(d)))
        if d==0:
            assert not p
            s['ties']+=1
            events.append((n,'tie',str(prior),'0'))
        elif abs(d)<=RADIUS:
            s['near']+=1
            events.append((n,'near',str(prior),str(d)))
        if d and (best[p] is None or abs(d)<=abs(best[p][1])):
            best[p]=[n,d] # latest if tied
        if local[p] is None or abs(d)<abs(local[p][1]):
            local[p]=[n,d] # first if tied
        if n%WINDOW==0:
            windows.append((n,str(d),local[0][0],str(local[0][1]),local[1][0],str(local[1][1])))
            local=[None,None]
    db.executemany('INSERT INTO events VALUES(?,?,?,?)',events)
    db.executemany('INSERT INTO windows VALUES(?,?,?,?,?,?)',windows)
    s.update(n=n,d=d,even=local[0],odd=local[1],best_even=best[0],best_odd=best[1])

def commit(root,db,old,row,counts,end,reference=None,elapsed=0,on_sealed=None):
    """Install immutable row before publishing its pointer and all events in one transaction."""
    s=dict(old)
    assert counts.stat().st_size==8*(end-s['n']) and end>s['n']
    check_row(row,end)
    if reference:
        assert old['n']==0 and end==BASE and sha(reference)==REF
    filename='row-%d.bin'%end
    tmp=root/'next.bin'
    if row!=tmp:
        shutil.copyfile(row,tmp)
    with tmp.open('r+b') as f:
        os.fsync(f.fileno())
    digest=sha(tmp)
    tmp.replace(root/filename)
    if on_sealed:
        # Both completed files are now separate from the next scan's outputs.
        # Only the main loop can commit a batch, in sequence, after a clean exit.
        on_sealed(end, filename)
    with db,counts.open('rb') as stream:
        source=reference.open('rb') if reference else None
        try:
            while s['n']<end:
                raw=stream.read(8*(1<<18))
                assert raw and len(raw)%8==0
                pop=array('Q',raw)
                if source:
                    assert pop==array('I',source.read(2*len(raw)))[::4], 'R371 count differs'
                observe(db,s,pop)
                db.execute('INSERT INTO batches VALUES(?,?)',(s['n'],zlib.compress(raw,1)))
            if source:
                assert not source.read(1)
                assert (s['d'],s['crosses'],s['ties'])==(-3274722294,69,0)
        finally:
            if source: source.close()
        assert s['n']==end and (s['d']-end)%2==0 and abs(s['d'])<=end*end
        s.update(when=stamp(),status='Running',checkpoint=filename,sha256=digest,
                 rate=round((end-old['n'])/elapsed,1) if elapsed else 0)
        db.execute('INSERT INTO checkpoints VALUES(?,?)',(end,json.dumps(s)))
    # A crash may leave an extra file, never a second copy of an event.
    keep={filename,old['checkpoint']}
    for path in root.glob('row-*.bin'):
        if path.name not in keep and path.stem[4:].isdigit():
            path.unlink()
    return s

def publish(root,db,s,status):
    s=dict(s,status=status,when=stamp())
    if status!='Running': s['rate']=0
    events=[dict(n=n,kind=k,previous=int(p),d=int(d)) for n,k,p,d in
            db.execute('SELECT * FROM events ORDER BY n,kind')]
    windows=[dict(n=n,d=int(d),even_n=x,even_d=int(a),odd_n=y,odd_d=int(b))
             for n,d,x,a,y,b in db.execute('SELECT * FROM windows ORDER BY n')]
    def write(name,cols,rows):
        f=io.StringIO()
        w=csv.writer(f)
        w.writerow(cols.split())
        w.writerows(rows)
        atomic(root/name,f.getvalue())
    for key,name in [('cross','crossovers'),('near','near-misses'),('tie','ties')]:
        def entries():
            for e in events:
                if e['kind']!=key: continue
                n,d=e['n'],e['d']
                yield n,n-1,e['previous'],d,(n*n+d)//2,(n*n-d)//2,('odd' if n%2 else 'even')
        write(name+'.csv','rows tick previous_lead lead black white parity',entries())
    write('windows.csv','last_rows lead closest_even_rows even_lead closest_odd_rows odd_lead',
          (list(w.values()) for w in windows))
    atomic(root/'status.json',json.dumps(s,indent=2)+'\n')
    atomic(root/'index.html',dashboard.render(s,events,windows))

def query(root,first,last,radius):
    """Read back any inclusive interval without touching the running job."""
    db=sqlite3.connect((root/'census.sqlite3').as_uri()+'?mode=ro',uri=True)
    db.execute('BEGIN')
    if not 1<=first<=last<=current(db)['n'] or radius<0: raise ValueError('invalid range')
    rec=db.execute('SELECT n,d FROM windows WHERE n<? ORDER BY n DESC LIMIT 1',(first,)).fetchone()
    n,d=(rec[0],int(rec[1])) if rec else (0,0)
    out=csv.writer(sys.stdout)
    out.writerow(['rows','tick','previous_lead','lead','black','white'])
    for end,data in db.execute('SELECT last_n,counts FROM batches WHERE last_n>? ORDER BY last_n',(n,)):
        pop=array('Q',zlib.decompress(data))
        for b in pop[n-(end-len(pop)):]:
            before=d
            n+=1
            d+=2*b-2*n+1
            if n>=first and abs(d)<=radius:
                out.writerow([n,n-1,before,d,(n*n+d)//2,(n*n-d)//2])
            if n==last:return

def gate(root):
    if (root/'PAUSE').exists():return 'Paused by owner'
    if shutil.disk_usage(root).free < (5<<30):return 'Paused for disk space'
    if 'AC Power' not in subprocess.check_output(['/usr/bin/pmset','-g','batt'],text=True).splitlines()[0]:
        return 'Paused on battery'
    if int(subprocess.check_output(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level']))!=1:
        return 'Paused for memory pressure'
    return ''

def shutdown(*_):
    global HALT
    HALT=True

def scan_plan(n,metal):
    # Scale the number of rows between checkpoints with the changing row width.
    # Both scanners accept exactly the same restart files and multiples of 256.
    work = 100_000_000_000_000 if metal else 20_000_000_000_000
    size = max(256,min(1<<22,(work//max(n,1))//256*256))
    end = n+size
    prog = './scan-metal' if metal else './scan'
    return end, [prog,str(n),str(end),str(WORKERS)]

def supervise(root,db):
    signal.signal(signal.SIGTERM,shutdown)
    signal.signal(signal.SIGINT,shutdown)
    s=resume(root,db)
    metal=os.access(root/'scan-metal',os.X_OK)
    running=None
    wake=None
    last_status=None
    end=started=None

    def launch(n,filename):
        nonlocal running,started,end
        assert running is None
        end,args=scan_plan(n,metal)
        args.extend([filename or '-','next.bin','counts.tmp'])
        started=time.monotonic()
        running=subprocess.Popen(args,cwd=root)

    def overlap(n,filename):
        if metal and not HALT and not gate(root):
            launch(n,filename)

    try:
        while not HALT:
            wait=gate(root)
            status=wait or 'Running'
            if wait and running is not None:
                if running.poll() is None:
                    running.terminate()
                    running.wait()
                running=None
            if wait and wake:
                wake.terminate()
                wake.wait()
                wake=None
            if status!=last_status:
                publish(root,db,s,status)
                last_status=status
            if wait:
                time.sleep(5)
                continue
            if not wake:
                wake=subprocess.Popen(['/usr/bin/caffeinate','-s','-w',str(os.getpid())])
            n=s['n']
            if running is None:
                launch(n,s['checkpoint'])
            interrupted=False
            while running.poll() is None:
                if HALT or gate(root):
                    interrupted=True
                    running.terminate()
                    running.wait()
                    break
                try: running.wait(timeout=5)
                except subprocess.TimeoutExpired: pass
            code=running.returncode
            running=None
            if interrupted:continue
            if metal and code==2:
                # Unavailable device or failed command. Discard the whole partial
                # batch. The CPU overwrites both temporaries from the same row.
                print('Metal unavailable at row %d, continuing on CPU'%n, file=sys.stderr,flush=True)
                metal=False
                continue
            if code:raise RuntimeError('scanner failed, exit %d'%code)
            s['engine']='Metal GPU' if metal else 'CPU · %d workers'%WORKERS
            sealed=root/'committing.tmp'
            (root/'counts.tmp').replace(sealed)
            s=commit(root,db,s,root/'next.bin',sealed,end,
                     elapsed=time.monotonic()-started,on_sealed=overlap)
            sealed.unlink()
            publish(root,db,s,'Running')
    finally:
        for p in (running,wake):
            if p and p.poll() is None:
                p.terminate()
                p.wait()
        publish(root,db,current(db),'Stopped' if HALT else 'Stopped after error')

def main():
    root=Path.cwd()
    if len(sys.argv)>1 and sys.argv[1]=='query':
        return query(root,*map(int,sys.argv[2:]))
    with (root/'writer.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        db=connect(root)
        if sys.argv[1:] and sys.argv[1]=='import':
            assert current(db)['n']==0
            s=commit(root,db,current(db),root/'initial.row',root/'initial.counts',BASE,
                     reference=Path(sys.argv[2]))
            publish(root,db,s,'Verified R371')
            print(s,flush=True)
        elif sys.argv[1:]==['run']:
            supervise(root,db)
        else: raise SystemExit('use run, import OLD_BANDS, or query FIRST LAST RADIUS')

if __name__=='__main__':
    main()

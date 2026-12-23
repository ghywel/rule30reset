"""Check arbitrary boundaries, re-entry, event edge cases and journal rollback."""
import contextlib
import io
from pathlib import Path
import subprocess
import sys
import random
from tempfile import TemporaryDirectory
import watch
from array import array

def check_pipeline(r,ref):
    """Stop with a batch in flight, resume twice and force device fallback."""
    import zlib
    from unittest.mock import patch
    root=r/'pipeline'
    root.mkdir()
    (root/'scan').symlink_to(r/'sim')
    gpu=root/'scan-metal'
    gpu.symlink_to(r/'metal')
    def plan(n,metal):
        end=n+32768
        return end, ['./scan-metal' if metal else './scan',str(n),str(end),'4']
    db=watch.connect(root)
    publish=watch.publish
    def until(n):
        def stop(root,db,state,status):
            if state['n']>=n:
                watch.shutdown()
            publish(root,db,state,status)
        with patch.object(watch,'scan_plan',plan),patch.object(watch,'gate',lambda root:''), \
             patch.object(watch,'publish',stop),patch.object(watch,'HALT',False):
            watch.supervise(root,db)
        s=watch.resume(root,db)
        assert s['n']==n
        data=b''.join(zlib.decompress(blob) for blob, in db.execute('SELECT counts FROM batches ORDER BY last_n'))
        assert data==ref[:n*8]
        return s['engine']
    assert until(65536)=='Metal GPU'
    # Induce a failure while the next GPU scan is already in flight.
    try:
        with patch.object(watch,'observe',side_effect=RuntimeError('rollback')):
            until(131072)
    except RuntimeError as e:
        assert str(e)=='rollback'
    else:
        raise AssertionError('missed rollback')
    assert watch.resume(root,db)['n']==65536
    assert until(196608)=='Metal GPU'
    gpu.unlink()
    gpu.write_text('#!/bin/sh\necho partial > counts.tmp\nexit 2\n')
    gpu.chmod(0o755)
    with contextlib.redirect_stderr(io.StringIO()) as errors:
        assert until(262144).startswith('CPU')
    assert 'continuing on CPU' in errors.getvalue()
    assert (root/watch.current(db)['checkpoint']).read_bytes()==(r/'real').read_bytes()
    db.close()
    print('GPU pipeline, in-flight rollback, restart and CPU fallback passed.')

def run(r):
    src=Path(__file__).resolve().parent/'scan.cpp'
    for name,flags in [('sim',[]),('scalar',['-DSCALAR','-DNO_SKIP'])]:
        subprocess.run(['c++','-std=c++17','-O3','-pthread',*flags,str(src),'-o',str(r/name)],check=True)
    metal=sys.platform=='darwin' and '--metal' in sys.argv
    if metal:
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-fobjc-arc',
                        '-framework','Foundation','-framework','Metal',str(src.with_name('metal.mm')),
                        '-o',str(r/'metal')],check=True)
    def calc(name,begin,end,threads,old,new,count):
        subprocess.run([str(r/name),str(begin),str(end),str(threads),str(r/old),
                        str(r/new),str(r/count)],check=True)
    calc('scalar',0,262144,1,'-','real','all')
    ref=(r/'all').read_bytes()
    x=1
    for t,b in enumerate(array('Q',ref[:8193*8])):
        assert bin(x).count("1")==b
        x=(x<<2)^(x|(x<<1))
    if metal:
        # Exercise prefix reuse across dispatches, nonuniform last dispatch,
        # full replay and restarts at the same cuts as the CPU.
        for begin,end in [(0,256),(256,4352),(4352,109056),(109056,262144)]:
            calc('metal',begin,end,10,'gpu','gpu.new','gcounts')
            (r/'gpu.new').replace(r/'gpu')
            assert (r/'gcounts').read_bytes()==ref[8*begin:8*end]
        assert (r/'gpu').read_bytes()==(r/'real').read_bytes()
        check_pipeline(r,ref)
    # Random rows exercise both tile boundaries and a partial final tile.
    rng=random.Random(379)
    for begin,size in ((256,256),(32768,512),(131072,4608),(254208,8704)):
        x=rng.getrandbits(2*begin) | 1 | (1<<(2*begin))
        (r/'in').write_bytes(x.to_bytes(8*(begin//32+1),'little'))
        names=['scalar','sim']+(['metal'] if metal else [])
        for name in names:
            args=[str(r/name),str(begin),str(begin+size),'10',str(r/'in')]
            files=[r/(name+ext) for ext in ('.row','.counts','.prior')]
            subprocess.run(args+list(map(str,files)),check=True)
            output=[f.read_bytes() for f in files]
            if name=='scalar':
                expected=output
            else:
                assert expected==output
    if metal:print('Metal replay, split, halo, random rows, previous rows and counts passed.')
    db=watch.connect(r)
    old=watch.current(db)
    for i,end in enumerate([256,65536,109056,197632,262144]):
        row=old['checkpoint'] or '-'
        calc('sim',old['n'],end,1+i%4,row,'next.bin','counts.tmp')
        assert (r/'counts.tmp').read_bytes()==ref[8*old['n']:8*end]
        if i==2: # crash before commit, then repeat it
            (r/'next.bin').unlink()
            assert watch.resume(r,db)==old
            calc('sim',old['n'],end,2,row,'next.bin','counts.tmp')
        new=watch.commit(r,db,old,r/'next.bin',r/'counts.tmp',end)
        db.close()
        db=watch.connect(r)
        old=watch.resume(r,db)
        assert old==new
    assert (r/old['checkpoint']).read_bytes()==(r/'real').read_bytes()
    assert old['best_even']==[49170,-4] and old['best_odd']==[49185,1]
    assert db.execute('SELECT COUNT(*) FROM windows').fetchone()[0]==4
    assert db.execute("SELECT n,previous,d FROM events WHERE kind='cross' ORDER BY n LIMIT 1").fetchone()==(49110,'285','-96')
    with contextlib.redirect_stdout(io.StringIO()) as result:
        watch.query(r,49169,49186,4)
    assert result.getvalue().splitlines()[1:]==['49170,49169,-215,-4,1208844448,1208844452','49185,49184,306,1,1209582113,1209582112']
    with contextlib.redirect_stdout(io.StringIO()) as result:
        watch.query(r,131070,131080,10**15)
    assert len(result.getvalue().splitlines())==12
    # Invalid row digest must refuse resume.
    bad=r/old['checkpoint']
    with bad.open('r+b') as f:
        f.seek(1); f.write(b'xyz')
    try:watch.resume(r,db)
    except RuntimeError:pass
    else:raise AssertionError('accepted corrupt checkpoint')
    db.close()
    # Synthetic counts have margins +1, -1, -1, +3, hence D=1,0,-1,2.
    sdir=r/'synthetic'
    sdir.mkdir()
    db=watch.connect(sdir)
    s=watch.current(db)
    watch.observe(db,s,[1,1,2,5])
    assert (s['ties'],s['near'],s['crosses'])==(1,3,1)
    assert db.execute("SELECT n FROM events WHERE kind='tie'").fetchone()[0]==2
    watch.publish(sdir,db,s,'Test')
    db.close()
    print('Scalar, Python, five restart slices, forced interruption, corruption, both parity minima, CSV and synthetic tie passed.')

if __name__=='__main__':
    with TemporaryDirectory() as tmp:run(Path(tmp))

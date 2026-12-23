"""Check arbitrary boundaries, re-entry, event edge cases and journal rollback."""
import contextlib
import io
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import watch
from array import array

def run(r):
    src=Path(__file__).resolve().parent/'scan.cpp'
    for name,flags in [('sim',[]),('scalar',['-DSCALAR','-DNO_SKIP'])]:
        subprocess.run(['c++','-std=c++17','-O3','-pthread',*flags,str(src),'-o',str(r/name)],check=True)
    def calc(name,begin,end,threads,old,new,count):
        subprocess.run([str(r/name),str(begin),str(end),str(threads),str(r/old),
                        str(r/new),str(r/count)],check=True)
    calc('scalar',0,262144,1,'-','real','all')
    ref=(r/'all').read_bytes()
    x=1
    for t,b in enumerate(array('Q',ref[:8193*8])):
        assert bin(x).count("1")==b
        x=(x<<2)^(x|(x<<1))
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

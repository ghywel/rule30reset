"""verify.py KIT OUT: build the kit files the ring needs, then Hearing and Least, in a new directory OUT, and run the
kit's own checker on their headlines. KIT is a checkout of the prize kit at 91db39579e6fde95c75096824a8a224e342aef4a."""
import re,os,pathlib,subprocess,sys,json,threading
P=pathlib.Path
here=P(__file__).resolve().parent
kit,out=P(sys.argv[1]).resolve(),P(sys.argv[2]).resolve()
d=out/'kit_modules'
d.mkdir(parents=True)
os.environ['PATH']=os.path.expanduser('~/.elan/bin:')+os.environ['PATH']
os.environ['ELAN_TOOLCHAIN']='leanprover/lean4:v4.35.0'
os.environ['LEAN_PATH']=str(d)
job={}; four=threading.Semaphore(4); failed=[]
def need(m):
    if m in job: return
    rel=m.replace('.','/'); txt=(kit/'lean'/(rel+'.lean')).read_text()
    deps=re.findall(r'^(?:public )?import (Ruliology[\w.]+)',txt,re.M)
    for i in deps: need(i)
    def work():
        for i in deps: job[i].join()
        t=d/(rel+'.lean'); t.parent.mkdir(parents=True,exist_ok=True); t.write_text(txt)
        with four:
            if subprocess.run(['lean','-o',rel+'.olean',rel+'.lean'],cwd=d,stdout=subprocess.DEVNULL).returncode: failed.append(m)
    job[m]=threading.Thread(target=work); job[m].start()
for m in ['Rule30WallPotential','Rule30CheckerboardLock','Rule30MultiStrainHealing']: need('Ruliology.CellularAutomata.'+m)
for t in job.values(): t.join()
assert not failed,failed
print('built',len(job),'kit files',flush=True)
os.environ['LEAN_PATH']=str(d)+os.pathsep+str(out)
def compile(mod,path):
    (out/(mod+'.lean')).write_text(path.read_text())
    subprocess.run(['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'],cwd=out,check=True)
compile('GrowingRing',here.parent/'GrowingRing.lean')
for m in ['Hearing','Outside','Least']: compile(m,here/(m+'.lean'))
print('compiled Hearing, Outside, Least',flush=True)
heads={'Hearing':'west_iff run_growth closes added_periodic never_of_two knocks_periodic pyramid_heard hearing_iff column_iff_tip first_heard late_window',
       'Outside':'outside white_outside','Least':'outside_short least crystal_ok'}
three=threading.Semaphore(3); said=[]
def guarded(f,*a):
    def g():
        with three:
            try: f(*a)
            except BaseException as e: failed.append((a,repr(e)[:300]))
    t=threading.Thread(target=g); t.start(); return t
def replay(mod): subprocess.run(['leanchecker',mod],cwd=out,check=True,stdout=subprocess.DEVNULL)
def run(mod,hs):
    args=['lean','--run',str(kit/'Check.lean'),mod,'--claim','partial']
    for h in hs: args+=['--headline','Ruliology.CellularAutomata.Rule30Hearing.'+h]
    text=subprocess.run(args,cwd=out,stdout=subprocess.PIPE,text=True).stdout
    return json.loads(text[text.index('{"claim"'):].splitlines()[0])
def good(mod,names):
    a=run(mod,names)
    assert a['verdict']=='pass' and a['replay']['ok'] and not a['newAxioms']
    assert len(a['headlines'])==len(names) and all(t['ok'] for t in a['headlines'])
    said.append(f"{mod}: {len(names)} headlines pass the kit's checker, {a['replay']['constants']} constants replayed, no new axioms")
def bad(mod): assert run(mod,['missing_headline'])['verdict']=='fail'
ts=[guarded(f,m,*(([heads[m].split()]) if f is good else [])) for m in heads for f in (replay,good,bad)]
for t in ts: t.join()
assert not failed,failed
print('\n'.join(sorted(said))); print('leanchecker passes on all three; a missing headline is rejected in all three')

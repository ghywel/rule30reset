"""claudeM5 (S61 assembly, as S60): usage: checks.py KIT_PIN DIR REPO : stock check, control, leanchecker, deep scans, closure (at most three at once)"""
import json,os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
kit,d,repo=sys.argv[1:4]
env={**os.environ,'PATH':os.path.expanduser('~/.elan/bin')+':'+os.environ['PATH'],'ELAN_TOOLCHAIN':'leanprover/lean4:v4.35.0','LEAN_PATH':f'{kit}/lean/.lake/build/lib/lean:{d}'}
H=['Rule30Submission.'+l for l in open(d+'/heads_portal.txt').read().split()]
def run(name,*a):
    t=time.time(); p=subprocess.run(a,cwd=kit+'/lean',env=env,capture_output=True,text=True); s=p.stdout+p.stderr
    open(f'{d}/{name}.log','w').write(s); return s,p.returncode,time.time()-t
def check(name,hs):
    s,c,t=run(name,'lean','--run','../Check.lean','Rule30Submission','--claim','partial',*sum((['--headline',h] for h in hs),[]))
    r=json.loads(s[s.index('{"claim"'):].split('\n')[0]); json.dump(r,open(f'{d}/{name}.json','w'),indent=1); return r,t
def stock():
    r,t=check('check-pin',H); ax=sorted({a for h in r['headlines'] for a in h.get('axioms',[])})
    return f"stock check {r['verdict']} {sum(bool(h.get('ok')) for h in r['headlines'])}/{len(H)} replay {r['replay']} new axioms {r['newAxioms']} axioms {ax} {t:.0f} s"
def control():
    r,t=check('control',[H[0],'Rule30Submission.no_such_headline']); return f"missing-name control {r['verdict']}"
def checker():
    s,c,t=run('leanchecker','leanchecker','Rule30Submission'); return f'leanchecker exit {c}, {t:.0f} s'
def deep(k): return lambda: f"deep scan {k} KB: "+run(f'deep-{k}','lean',f'--tstack={k}','--run',repo+'/research/phase2/borrowed/s37/claudeM5_deep_scan.lean','Rule30Submission','0')[0].strip().split('\n')[-1]
def closure(): return 'closure\n'+'\n'.join(run('closure','lean','--run',repo+'/research/phase2/representation/s45/assembly/claudeM5_core_closure.lean','Rule30Submission')[0].split('\n')[:6])
with ThreadPoolExecutor(3) as ex:
    for x in ex.map(lambda f:f(),[stock,checker,control,deep(8192),deep(6144),deep(4096),closure]): print(x,flush=True)

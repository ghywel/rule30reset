import re,os,pathlib,subprocess,sys,json
P=pathlib.Path
here=P(__file__).resolve().parent
kit=P(sys.argv[1]).resolve()
out=P(sys.argv[2]).resolve()
out.mkdir()
d=out/'kit_modules'
d.mkdir(parents=True,exist_ok=True)
os.environ['PATH']=os.path.expanduser('~/.elan/bin:')+os.environ['PATH']
os.environ['ELAN_TOOLCHAIN']='leanprover/lean4:v4.35.0'
os.environ['LEAN_PATH']=str(d)
seen=set()
def build(m):
 if m in seen:return
 seen.add(m)
 rel=m.replace('.','/')
 txt=(kit/'lean'/(rel+'.lean')).read_text()
 for i in re.findall(r'^(?:public )?import (Ruliology[\w.]+)',txt,re.M): build(i)
 target=d/(rel+'.lean')
 target.parent.mkdir(parents=True,exist_ok=True)
 target.write_text(txt)
 subprocess.run(['lean','-o',rel+'.olean',rel+'.lean'],cwd=d,check=True,stdout=subprocess.DEVNULL)
for m in ['Rule30WallPotential','Rule30CheckerboardLock','Rule30MultiStrainHealing','Rule30CheckerboardPerturbationCones']:build('Ruliology.CellularAutomata.'+m)
print('built',len(seen),flush=True)
os.environ['LEAN_PATH']=str(d)+os.pathsep+str(out)
def check(mod,ns,path,names):
    (out/(mod+'.lean')).write_text(path.read_text())
    subprocess.run(['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'],cwd=out,check=True)
    subprocess.run(['leanchecker',mod],cwd=out,check=True,stdout=subprocess.DEVNULL)
    def run(hs):
        args=['lean','--run',str(kit/'Check.lean'),mod,'--claim','partial']
        for h in hs:args.extend(['--headline','Ruliology.CellularAutomata.Rule30'+ns+'.'+h])
        text=subprocess.run(args,cwd=out,stdout=subprocess.PIPE,text=True).stdout
        return json.loads(text[text.index('{"claim"'):].splitlines()[0])
    audit=run(names)
    assert audit['verdict']=='pass' and audit['replay']['ok'] and not audit['newAxioms']
    assert len(audit['headlines'])==len(names) and all(t['ok'] for t in audit['headlines'])
    assert run(['missing_headline'])['verdict']=='fail'
    print(mod,len(names),'headlines',audit['replay']['constants'],'constants; missing headline rejected')
check('GrowingRing','GrowingRing',here/'GrowingRing.lean',
      'col_ok square_window no_complement_window no_eventual_antiperiod no_constant east_cut east_locked past_lock ray_period wheel_lower no_padded_return no_four west_unfrozen'.split())
check('PhaseJoin','PhaseJoin',here/'PhaseJoin.lean',
      'join_cut single_cut tail_persists change_tick step_conjugacy step_reads_ring first_lock'.split())
check('Bridge','Bridge',here/'Bridge.lean',
      'next_mismatch locks_of_local local_of_locks weight_equivalence full_equivalence forces_of_byTime byTime_of_forces same_deadline uniform_deadline'.split())
check('Splice','Splice',here/'Splice.lean',
      'splice glide_blocks_hit no_glide_of_entry'.split())

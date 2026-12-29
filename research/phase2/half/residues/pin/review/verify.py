"""Check OneRecord.lean at a commit of the kit: python3 verify.py KIT_CLONE COMMIT WORK_DIRECTORY"""
import json, os, pathlib, re, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
kit, commit, work = pathlib.Path(sys.argv[1]).resolve(), sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
work.mkdir(parents=True)
os.environ['PATH'] = os.path.expanduser('~/.elan/bin:') + os.environ['PATH']
os.environ['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.35.0'
os.environ['LEAN_PATH'] = str(work)
show = lambda path: subprocess.run(['git', '-C', str(kit), 'show', f'{commit}:{path}'], check=True, capture_output=True, text=True).stdout
seen = set()
def build(m):
    if m in seen: return
    seen.add(m)
    rel = m.replace('.', '/')
    text = show(f'lean/{rel}.lean')
    for i in re.findall(r'^(?:public )?import (Ruliology[\w.]+)', text, re.M): build(i)
    (work / (rel + '.lean')).parent.mkdir(parents=True, exist_ok=True)
    (work / (rel + '.lean')).write_text(text)
    subprocess.run(['lean', '-o', rel + '.olean', rel + '.lean'], cwd=work, check=True, stdout=subprocess.DEVNULL)
C = 'Ruliology.CellularAutomata.'
for m in ['Rule30Prize', 'Rule30Realization']: build(C + m)
print(len(seen), 'kit modules built at', commit[:8])
(work / 'OneRecord.lean').write_text((here / 'OneRecord.lean').read_text())
subprocess.run(['lean', '-DwarningAsError=true', '-o', 'OneRecord.olean', 'OneRecord.lean'], cwd=work, check=True)
subprocess.run(['leanchecker', 'OneRecord'], cwd=work, check=True, stdout=subprocess.DEVNULL)
(work / 'Check.lean').write_text(show('Check.lean'))
def audit(names):
    a = ['lean', '--run', 'Check.lean', 'OneRecord', '--claim', 'partial']
    for n in names: a += ['--headline', C + 'Rule30EventRecord.' + n]
    t = subprocess.run(a, cwd=work, capture_output=True, text=True).stdout
    return json.loads(t[t.index('{"claim"'):].splitlines()[0])
H = ['density_center', 'one_record', 'one_record_every_density', 'record_decides_neither']
r = audit(H)
assert r['verdict'] == 'pass' and r['replay']['ok'] and not r['newAxioms'] and all(h['ok'] for h in r['headlines'])
assert audit(['missing_headline'])['verdict'] == 'fail'
print(len(H), 'headlines pass, no new axioms,', r['replay']['constants'], 'constants replayed; a missing headline is rejected')

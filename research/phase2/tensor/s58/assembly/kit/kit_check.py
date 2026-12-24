"""usage: kitcheck.py KIT HEADS OUT : stock partial check, missing-name control and leanchecker for each module in HEADS"""
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
kit, heads, out = sys.argv[1:4]
env = {**os.environ, 'PATH': os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'], 'ELAN_TOOLCHAIN': 'leanprover/lean4:v4.35.0',
       'LEAN_PATH': kit + '/lean/.lake/build/lib/lean'}
N = 'Ruliology.CellularAutomata.'
by = {}
for l in open(heads).read().split(): by.setdefault(l.split('.')[0], []).append(N + l)
def check(mod, names):
    a = sum((['--headline', n] for n in names), [])
    t = subprocess.run(['lean', '--run', '../Check.lean', N + mod, '--claim', 'partial', *a], cwd=kit + '/lean', env=env, capture_output=True, text=True)
    s = t.stdout + t.stderr
    return json.loads(s[s.index('{"claim"'):].split('\n')[0])
def one(mod):
    d = check(mod, by[mod]); json.dump(d, open(f'{out}/{mod}.json', 'w'), indent=1)
    c = check(mod, [by[mod][0], N + mod + '.no_such_headline'])
    r = subprocess.run(['leanchecker', N + mod], cwd=kit + '/lean', env=env, capture_output=True, text=True)
    ax = sorted({x for h in d['headlines'] for x in h.get('axioms', [])})
    return (f"{mod}: {d['verdict']}, {sum(1 for h in d['headlines'] if h.get('ok'))}/{len(by[mod])}, replay {d['replay']}, new axioms {d['newAxioms']}, "
            f"axioms {ax}, control {c['verdict']}, leanchecker exit {r.returncode}")
with ThreadPoolExecutor(3) as ex:
    for x in ex.map(one, by): print(x)

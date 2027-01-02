"""claudeM5 (S61, reused for S62): stock Check.lean, a missing-name control and leanchecker on kit modules, at most three at once.
usage: python3 -I kit_checks.py KIT_LEAN_DIR MODULE:NAME,NAME,... [MODULE:...]
A NAME with a dot is taken as it is, after the prefix: Rule30PredecessorCounts has its theorems in the namespace Rule30 (S77)."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
lean, specs = sys.argv[1], sys.argv[2:]
env = {**os.environ, 'PATH': os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'],
       'ELAN_TOOLCHAIN': 'leanprover/lean4:v4.35.0'}
P = 'Ruliology.CellularAutomata.'
def run(*a):
    p = subprocess.run(['lake', 'env', *a], cwd=lean, env=env, capture_output=True, text=True); return p.stdout + p.stderr, p.returncode
def check(mod, heads):
    s, _ = run('lean', '--run', '../Check.lean', P + mod, '--claim', 'partial', *sum((['--headline', P + h if '.' in h else P + mod + '.' + h] for h in heads), []))
    return json.loads(s[s.index('{"claim"'):].split('\n')[0])
def one(spec):
    mod, names = spec.split(':'); heads = names.split(','); t = time.time()
    r = check(mod, heads); c = check(mod, [heads[0], 'no_such_headline'])
    _, lc = run('leanchecker', P + mod)
    ax = sorted({a for h in r['headlines'] for a in h.get('axioms', [])})
    ok = sum(bool(h.get('ok')) for h in r['headlines'])
    return (f"{mod}: {r['verdict']}, {ok}/{len(heads)}, replay {r['replay']}, new axioms {r['newAxioms']}, axioms {ax}, "
            f"control {c['verdict']}, leanchecker exit {lc}, {time.time() - t:.0f} s" + (f"\n  Check.lean's reason: {'; '.join(r['reasons'])}" if r['reasons'] else ''))
with ThreadPoolExecutor(3) as ex:
    for line in ex.map(one, specs): print(line, flush=True)

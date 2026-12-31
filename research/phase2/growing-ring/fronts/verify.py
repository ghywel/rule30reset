"""verify.py KIT OUT: build the needed kit modules from source, then Bridge, Splice, Speed and Mismatches, and check the headlines.

KIT is a checkout of Rule30PrizeKit, OUT a new directory. Each module is replayed by leanchecker and by the kit's Check.lean,
which reports the axioms. A headline that does not exist must be refused.
"""
import json, os, pathlib, re, subprocess, sys

here = pathlib.Path(__file__).resolve().parent
kit, out = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve()
mods = out / 'kit_modules'
mods.mkdir(parents=True)
os.environ['PATH'] = os.path.expanduser('~/.elan/bin:') + os.environ['PATH']
os.environ['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.35.0'
os.environ['LEAN_PATH'] = str(mods)
order = []


def closure(m):
    if m in order:
        return
    text = (kit / 'lean' / (m.replace('.', '/') + '.lean')).read_text()
    for i in re.findall(r'^(?:public )?import (Ruliology[\w.]+)', text, re.M):
        closure(i)
    order.append(m)
    target = mods / (m.replace('.', '/') + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)


for m in ('Rule30Prize', 'Rule30CheckerboardPerturbationCones'):
    closure('Ruliology.CellularAutomata.' + m)
for m in order:
    rel = m.replace('.', '/')
    subprocess.run(['lean', '-o', rel + '.olean', rel + '.lean'], cwd=mods, check=True, stdout=subprocess.DEVNULL)
print('kit modules built', len(order), flush=True)
os.environ['LEAN_PATH'] = str(mods) + os.pathsep + str(out)


def check(mod, folder, space, names):
    (out / (mod + '.lean')).write_text((folder / (mod + '.lean')).read_text())
    subprocess.run(['lean', '-DwarningAsError=true', '-o', mod + '.olean', mod + '.lean'], cwd=out, check=True)
    subprocess.run(['leanchecker', mod], cwd=out, check=True, stdout=subprocess.DEVNULL)

    def run(heads):
        args = ['lean', '--run', str(kit / 'Check.lean'), mod, '--claim', 'partial']
        for h in heads:
            args += ['--headline', 'Ruliology.CellularAutomata.' + space + '.' + h]
        text = subprocess.run(args, cwd=out, stdout=subprocess.PIPE, text=True).stdout
        return json.loads(text[text.index('{"claim"'):].splitlines()[0])
    good = run(names)
    assert good['verdict'] == 'pass' and good['replay']['ok'] and not good['newAxioms']
    assert len(good['headlines']) == len(names) and all(h['ok'] for h in good['headlines'])
    assert run(['missing_headline'])['verdict'] == 'fail'
    print(mod, len(names), 'headlines,', good['replay']['constants'], 'constants, missing headline refused', flush=True)


check('Bridge', here.parent, 'Rule30Bridge', 'next_mismatch weight_equivalence full_equivalence same_deadline'.split())
check('Splice', here.parent, 'Rule30Splice', 'splice glide_blocks_hit no_glide_of_entry'.split())
check('Speed', here, 'Rule30CheckerboardFronts',
      'front_step front_run mismatch_within lock_of_cleared attained locks_iff_outruns beside_black'.split())
check('Mismatches', here, 'Rule30CheckerboardFronts',
      'two_by_19 three_within_120 not_by_18 growth_in_place three_in_place'.split())

"""Clean Lean check. Supply the kit's lean directory, or use the workspace default.
Run with Lean 4.35.0 on PATH. No downloads or edits to the kit.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, os, re, subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('kit', nargs='?', type=Path, default=here.parents[2] / 'Rule30PrizeKit' / 'lean')
parser.add_argument('--kit-olean', type=Path, help='Use an existing kit build instead of rebuilding its dependencies')
args = parser.parse_args()
kit = args.kit.resolve()
inputs = {}
dep = re.compile(r'^(?:public |private |meta )*import\s+(?:all\s+)?([\w.]+)', re.M)


def visit(name):
    if name in inputs:
        return
    local = '.' not in name
    root = here if local else kit
    if local and name in ("Aligned", "Delayed"):
        root = here.parent / "tensor"
    src = root / (name.replace('.', '/')+'.lean')
    for sub in dep.findall(src.read_text()):
        if sub in ('Aligned','Delayed') or sub.startswith('Ruliology.') or (here / (sub+'.lean')).exists():
            visit(sub)
    inputs[name] = (root, src, local)


for p in sorted(here.glob('*.lean')):
    visit(p.stem)
print(len(inputs), 'modules including kit dependencies', flush=True)
with TemporaryDirectory(prefix='rule30-check-') as out:
    paths = [out]
    if args.kit_olean:
        cache = args.kit_olean.resolve()
        for name, (_, _, local) in inputs.items():
            if not local and not (cache / (name.replace('.', '/')+'.olean')).is_file():
                raise SystemExit('Missing kit artifact for ' + name)
        paths.append(str(cache))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    for name, (root, src, local) in inputs.items():
        if args.kit_olean and not local:
            continue
        artifact = Path(out) / (name.replace('.', '/')+'.olean')
        artifact.parent.mkdir(parents=True, exist_ok=True)
        print(name, flush=True)
        flags = ['-DwarningAsError=true'] if local else []
        subprocess.run(['lean', *flags, '-o', str(artifact), str(src.relative_to(root))],
                       cwd=root, env=env, check=True)
        if local:
            subprocess.run(['leanchecker', name], cwd=root, env=env, check=True)
    print('OK', sum(v[2] for v in inputs.values()), 'local modules checked')

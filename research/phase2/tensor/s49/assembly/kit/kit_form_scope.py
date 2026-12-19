"""claudeM5: write the kit revision of S49 for #765 after the maintainer's scope review: the two catalogue modules
Rule30DiagonalReversal and Rule30ReversalLags (scope_form.py), their imports, rows and the catalogue count.

usage: python3 -I kit_form_scope.py KIT_ROOT [PORTAL_ID]

Both `public import` lines go at the end of lean/Ruliology.lean and both rows (row-main.md, row-lags.md) at the end of
the table *Added in the kit* in lean/README.md, in that order, with `{PORTAL_ID}` filled when PORTAL_ID is given. The
catalogue count in Rule30PrizeKit.lean is raised to the number of module files. Run it on a clean checkout of kit main.
"""
import importlib.util, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
kit = pathlib.Path(sys.argv[1])
pid = sys.argv[2] if len(sys.argv) > 2 else '{PORTAL_ID}'
NAMES = ('Rule30DiagonalReversal', 'Rule30ReversalLags')

spec = importlib.util.spec_from_file_location('scope_form', HERE.parent / 'scope_form.py')
form = importlib.util.module_from_spec(spec)
spec.loader.exec_module(form)
modules = form.generate()
lib = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
for name in NAMES:
    assert not (lib / (name + '.lean')).exists(), ('already in the catalogue', name)
    (lib / (name + '.lean')).write_text(modules[name], encoding='utf-8')

ruli = kit / 'lean' / 'Ruliology.lean'
t = ruli.read_text(encoding='utf-8')
imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
t = t[:imports[-1]] + ''.join('public import Ruliology.CellularAutomata.' + n + '\n' for n in NAMES) + t[imports[-1]:]
ruli.write_text(t, encoding='utf-8')

rows = ''
for f in ('row-main.md', 'row-lags.md'):
    row = (HERE / f).read_text(encoding='utf-8').strip('\n')
    assert row.count('{PORTAL_ID}') == 2 and len(row) <= 1900 and len(row.split(' | ')) == 4
    rows += row.replace('{PORTAL_ID}', pid) + '\n'
readme = kit / 'lean' / 'README.md'
t = readme.read_text(encoding='utf-8')
added = t.index('## Added in the kit')
section = t[added:t.index('## Certificate data')]
ends = [m.end() for m in re.finditer(r'^\| `[^\n]*\|\n', section, flags=re.M)]
t = t[:added + ends[-1]] + rows + t[added + ends[-1]:]
readme.write_text(t, encoding='utf-8')

count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
root = kit / 'Rule30PrizeKit.lean'
t = root.read_text(encoding='utf-8')
old = re.search(r'the whole catalog, (\d+) modules', t)
t = t[:old.start(1)] + str(count) + t[old.end(1):]
root.write_text(t, encoding='utf-8')
print('kit form written:', ', '.join(NAMES), '; rows', [len(r) for r in rows.splitlines()], 'characters; catalogue',
      old.group(1), '->', count)

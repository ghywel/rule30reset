"""claudeM5: write the kit form of S49, the catalogue module Rule30DiagonalReversal, and list it.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The module is revision_form.py's output, packet b: packet a's module (module_form.py: R271's file, claudeM5's
omission section, gptM5's FullTest) with gptM5's R274 additions, as reviewed (SHA-256 c682afb1...). It imports only
Rule30Prize. The row is gptM5's R274 text, release/revision/kit-row.md, checked by SHA-256.
Then the module's `public import` goes at the end of lean/Ruliology.lean, its row at the end of the table
*Added in the kit* in lean/README.md, with `{PORTAL_ID}` left in the credit line unless PORTAL_ID is given, and the
catalogue count in Rule30PrizeKit.lean is raised to the number of module files.
"""
import hashlib, importlib.util, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
kit = pathlib.Path(sys.argv[1])
portal_id = sys.argv[2] if len(sys.argv) > 2 else None
NAME = 'Rule30DiagonalReversal'
ROOT = 'Ruliology.CellularAutomata.' + NAME

spec = importlib.util.spec_from_file_location('revision_form', HERE.parent / 'revision_form.py')
form = importlib.util.module_from_spec(spec)
spec.loader.exec_module(form)
(kit / 'lean' / 'Ruliology' / 'CellularAutomata' / (NAME + '.lean')).write_text(form.generate(), encoding='utf-8')

ruli = kit / 'lean' / 'Ruliology.lean'
t = ruli.read_text(encoding='utf-8')
assert 'import ' + ROOT + '\n' not in t
imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
t = t[:imports[-1]] + 'public import ' + ROOT + '\n' + t[imports[-1]:]
ruli.write_text(t, encoding='utf-8')

pid = portal_id or '{PORTAL_ID}'
row_file = HERE.parent.parent / 'release' / 'revision' / 'kit-row.md'
raw = row_file.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '8e9140c8a3983f5de4677ca946e1ae2bd442d87225c2cc9ffc398067ae26a030', 'row moved'
ROW = raw.decode('utf-8').strip('\n')
assert ROW.count('{PORTAL_ID}') == 2 and ROW.startswith('| `Rule30DiagonalReversal` | 2026-12-19 |')
ROW = ROW.replace('{PORTAL_ID}', pid) + '\n'
cells = ROW.rstrip('\n').split(' | ')
assert len(cells) == 4 and all('|' not in c for c in cells[1:3]), 'a pipe inside a cell'
assert len(ROW.rstrip('\n')) <= 1900, ('row too long', len(ROW))
readme = kit / 'lean' / 'README.md'
t = readme.read_text(encoding='utf-8')
added = t.index('## Added in the kit')
cert = t.index('## Certificate data')
section = t[added:cert]
rows = [m.end() for m in re.finditer(r'^\| `[^\n]*\|\n', section, flags=re.M)]
t = t[:added + rows[-1]] + ROW + t[added + rows[-1]:]
readme.write_text(t, encoding='utf-8')

count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
root = kit / 'Rule30PrizeKit.lean'
t = root.read_text(encoding='utf-8')
old = re.search(r'the whole catalog, (\d+) modules', t)
assert old, 'catalogue count not found'
t = t[:old.start(1)] + str(count) + t[old.end(1):]
root.write_text(t, encoding='utf-8')
print('kit form written:', NAME, '; row', len(ROW.rstrip('\n')), 'characters; catalogue', old.group(1), '->', count)

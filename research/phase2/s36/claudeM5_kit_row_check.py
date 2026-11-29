"""claudeM5: make a contributed catalogue row pass the kit's sandbox check, and set the catalogue's module count.

The maintainers' check takes the row's headline column and checks each name as a constant declared in the row's own
module: name `h` in the row of module `M` is `Ruliology.CellularAutomata.M.h`. A headline declared in a certificate
module of the same namespace fails there ("the module declares no constant"), as on #463. So the headline column
keeps only names the module declares; the description may still name the others. The count of `import Ruliology`
modules in Rule30PrizeKit.lean is set to the number of catalogue module files.
Usage (from the kit checkout's root): python3 -I claudeM5_kit_row_check.py MODULE HEADLINE [HEADLINE ...]
Prints the --headline arguments for Check.lean.
"""
import pathlib, re, sys

module, heads = sys.argv[1], sys.argv[2:]
src = pathlib.Path('lean/Ruliology/CellularAutomata') / f'{module}.lean'
text = src.read_text(encoding='utf-8')
for h in heads:
    last = h.split('.')[-1]
    assert re.search(rf'^(theorem|def|lemma) {re.escape(last)}\b', text, re.M), f'{module} does not declare {h}'
readme = pathlib.Path('lean/README.md')
t = readme.read_text(encoding='utf-8')
rows = [l for l in t.split('\n') if re.match(rf'\| `{re.escape(module)}` \| \d{{4}}-\d\d-\d\d \|', l)]  # the catalogue row, not a timing row
assert len(rows) == 1, len(rows)
cells = rows[0].split(' | ')
cells[-1] = ', '.join(f'`{h}`' for h in heads) + ' |'
t = t.replace(rows[0], ' | '.join(cells))
readme.write_text(t, encoding='utf-8')
count = sum(1 for _ in pathlib.Path('lean/Ruliology').rglob('*.lean'))
root = pathlib.Path('Rule30PrizeKit.lean')
r = root.read_text(encoding='utf-8')
new, n = re.subn(r'brings the whole catalog, \d+ modules', f'brings the whole catalog, {count} modules', r)
assert n == 1
root.write_text(new, encoding='utf-8')
print(' '.join(f'--headline Ruliology.CellularAutomata.{module}.{h}' for h in heads))
print(f'# catalogue count {count}', file=sys.stderr)

"""claudeM5: write the kit form of S49, the catalogue module Rule30DiagonalReversal, and list it.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The module is module_form.py's output: gptM5's proposed kit module (R271) byte for byte, two docstring bullets,
claudeM5's omission section (M297) and gptM5's FullTest supplement in `namespace Full`. It imports only Rule30Prize.
Then the module's `public import` goes at the end of lean/Ruliology.lean, its row at the end of the table
*Added in the kit* in lean/README.md, with `{PORTAL_ID}` left in the credit line unless PORTAL_ID is given, and the
catalogue count in Rule30PrizeKit.lean is raised to the number of module files.
"""
import importlib.util, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
kit = pathlib.Path(sys.argv[1])
portal_id = sys.argv[2] if len(sys.argv) > 2 else None
NAME = 'Rule30DiagonalReversal'
ROOT = 'Ruliology.CellularAutomata.' + NAME

spec = importlib.util.spec_from_file_location('module_form', HERE.parent / 'module_form.py')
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
ROW = ('| `Rule30DiagonalReversal` | 2026-12-19 | Diagonal reversals, one-bit recovery and skippable readings. Record '
       'site +1 at a white centre date and site −d one tick earlier per step west. With the centre known, one common '
       'self-dual bit per white date recovers the whole western triangle, even with a free eastern input '
       '(`decodeTriangle`). A fixed observer of depth `D` with the first `D−1` western bits decodes every such '
       'history exactly when it commutes with complement on realizable white records (`decodes_iff_whiteDual`). '
       'For full histories a reading can be omitted exactly when the centre and the eastern bits recovered on earlier '
       'white dates fix the current eastern bit (`decodeDetermined`, `determined_iff_eastFixed`). After a white date '
       'whose western neighbour is black, a second white date always can be (`whiteRepeat`). For the single seed, '
       'if the centre is eventually periodic, every fixed self-dual report stays aperiodic after any omission rule '
       'that reads a bounded patch of recovered cells and omits only fixed bits (`omittedAperiodic`, '
       '`determinedAperiodic`). Under a period `p`, any `K` cycle offsets with at most `K` western words give one '
       'difference with arbitrarily late reversals (`everyDifferenceSet`). Contributed by Gareth Herbert with Claude '
       '(Anthropic) and GPT (OpenAI) as Rule 30 Prize submission [' + pid
       + '](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/' + pid + '). | `decodeTriangle`, '
       '`decodes_iff_whiteDual`, `decodeDetermined`, `determined_iff_eastFixed`, `omittedAperiodic`, '
       '`determinedAperiodic`, `everyDifferenceSet` |\n')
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

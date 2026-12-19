"""claudeM5: write the kit form of S48 as one catalogue module, Rule30SparsePhase, and list it.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The sources are the portal form's four local files, in the same order, each in its own section: SparseSpan and
SparsePhase (proposal/), ThreeWhites (the period study's folder) and the bridge ExitBridge (review/).
What changes for the catalogue:
* The kit code that the portal form carries is imported instead: `Rule30FivePairRelay` (also with `import all`, for
  the private counting lemmas, as the local files do), `Rule30WallPotential` and `Rule30ExitPhase`.
* One module. The phase theorems keep the namespace `Ruliology.CellularAutomata.Rule30SparsePhase`; the interval
  bounds move to `Rule30SparsePhase.Span`, the three-white ceiling to `Rule30SparsePhase.ThreeWhites` and the
  bridge to `Rule30SparsePhase.Exit`. So the portal's `Rule30Submission.Rule30SparseSpan.periodLimit` is the
  catalogue's `Rule30SparsePhase.Span.periodLimit`. The opens follow the renaming.
* The definitions the module introduces (`Span.limit`, `NoSplit`, `Change`, `FixedExcept`, `Active`) are new; the
  white count is the kit's `Rule30FivePairRelay.count` and rows evolve by `Rule30Realization.evol`.
Then the module's `public import` goes at the end of lean/Ruliology.lean, its row at the end of the table
*Added in the kit* in lean/README.md, with `{PORTAL_ID}` left in the credit line unless PORTAL_ID is given, and the
catalogue count in Rule30PrizeKit.lean is raised to the number of module files.
"""
import pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
PERIODS = HERE.parent.parent.parent
kit = pathlib.Path(sys.argv[1])
portal_id = sys.argv[2] if len(sys.argv) > 2 else None
NAME = 'Rule30SparsePhase'
BASE = 'Ruliology.CellularAutomata.'
ROOT = BASE + NAME
CA = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
# (file, its namespace, the catalogue namespace)
PARTS = [
    (PERIODS / 'proposal' / 'SparseSpan.lean', 'Rule30SparseSpan', NAME + '.Span'),
    (PERIODS / 'ThreeWhites.lean', 'Rule30ThreeWhites', NAME + '.ThreeWhites'),
    (PERIODS / 'proposal' / 'SparsePhase.lean', 'Rule30SparsePhase', NAME),
    (PERIODS / 'review' / 'ExitBridge.lean', 'Rule30SparseExit', NAME + '.Exit'),
]
LOCAL = {'SparseSpan', 'SparsePhase'}
IMPORTS = ('public import Ruliology.CellularAutomata.Rule30FivePairRelay\n'
           'import all Ruliology.CellularAutomata.Rule30FivePairRelay\n'
           'public import Ruliology.CellularAutomata.Rule30WallPotential\n'
           'public import Ruliology.CellularAutomata.Rule30ExitPhase\n')
KIT_IMPORTS = {'Ruliology.CellularAutomata.Rule30FivePairRelay', 'Ruliology.CellularAutomata.Rule30WallPotential',
               'Ruliology.CellularAutomata.Rule30ExitPhase'}


def body(path, old, new):
    out = []
    for line in path.read_text(encoding='utf-8').splitlines():
        if line == 'module' or line == '@[expose] public section':
            continue
        m = re.match(r'^(?:public )?import (?:all )?(\S+)$', line)
        if m:
            assert m[1] in LOCAL or m[1] in KIT_IMPORTS, (path.name, m[1])
            continue
        if line in (f'namespace {BASE}{old}', f'end {BASE}{old}'):
            line = line.replace(BASE + old, BASE + new)
        elif line.startswith('open '):
            line = re.sub(r'\bRule30SparseSpan\b', NAME + '.Span', line)
        assert 'Rule30SparseSpan' not in line and 'Rule30ThreeWhites' not in line \
            and 'Rule30SparseExit' not in line, (path.name, line)
        out.append(line)
    text = '\n'.join(out).strip() + '\n'
    assert text.count(f'namespace {BASE}{new}\n') == 1 and text.count(f'end {BASE}{new}') == 1, path.name
    return 'section\n\n' + text + '\nend\n'


MAIN_DOC = """/-!
# Sparse periods and the one phase where the west can change

Fix a row with a leftmost black cell and a site `m`. Suppose column `m` has period `p > 0` from `T` and let `k`
be the number of white ticks in `[T, T+p)`. Neither the transient nor the minimality of `p` is assumed.

* `Span.segmentLimit`: an interval from `T` on that ends at a white date `v`, where the eastern neighbour differs
  between `v` and `v+p`, has length at most `Span.limit` of its white count, `v` included. No initial edge is
  needed for this. `Span.limit` begins 0, 9, 23, 48, 82 and continues `b + (13(b/4+1)+10)/2` (`Span.firstLimits`):
  the backwards scan of `Rule30SparseWhitePeriods` and `Rule30FivePairRelay`, with the moving wall of
  `Rule30WallPotential` for its black runs and a width-15 strip check for four whites.
* `Span.periodLimit`: `p ≤ Span.limit k`, which improves `Rule30FivePairRelay.span` from four whites on
  (82 against 139). `ThreeWhites.period47`: `p ≤ 47` when `k = 3`, by two turns of each remaining word.
* `threshold`, `bands`: if `k = 1` or `p > 9 + Span.limit (k-1)`, the cycle cannot be cut into two arcs that
  each end at such a change (`NoSplit k p`), since `Span.limit` is convex.
* `least`: then every eventual period of the column, from any onset, is at least `p`.
* `single`, `active`, `uniquePhase`: then from `T+p` the western neighbour is constant on each phase but one.
  That phase `r` is white. For every positive multiple `h` of `p`, every white date from `T+p` on where the
  eastern neighbour differs at lag `h` lies on phase `r`, and arbitrarily late such dates exist, at which the
  western neighbour differs too. The window is that of `Rule30FiniteMaskedJen.periodic_window`.
* `Exit.exitAtSparse`: for the single seed's centre with `p > 1`, every return to that phase from `T+p` on is a
  refined white phase of `Rule30ExitPhase` at stride `p` itself, where `Rule30ExitPhase.phase_of_periodic`
  refines to a multiple of `p`. Its exit signal is not eventually periodic, so the phase lies in one of the two
  nontrivial cases of `Rule30ExitPhase.ExitBoundCore`.

These are necessary conditions on an eventual period. None of them settles a prize problem.
-/"""

main_module = ('module\n\n' + IMPORTS + '\n' + MAIN_DOC + '\n\n@[expose] public section\n\n'
               + '\n'.join(body(*part) for part in PARTS))
for word in ('claude', 'gpt', 'R26', 'M29', 'Rule30Submission', '.py', '.md', 'census', 'S48', 'proposal'):
    assert word.lower() not in main_module.lower(), ('internal name left in the kit form', word)
(CA / (NAME + '.lean')).write_text(main_module, encoding='utf-8')

ruli = kit / 'lean' / 'Ruliology.lean'
t = ruli.read_text(encoding='utf-8')
assert 'import ' + ROOT + '\n' not in t
imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
t = t[:imports[-1]] + 'public import ' + ROOT + '\n' + t[imports[-1]:]
ruli.write_text(t, encoding='utf-8')

pid = portal_id or '{PORTAL_ID}'
ROW = ('| `Rule30SparsePhase` | 2026-12-19 | Sparse periods and the one phase where the west can change. For a row '
       'with a leftmost black cell, let column `m` have period `p > 0` from `T`, with `k` white ticks per period. '
       'Then `p ≤ Span.limit k`, where `Span.limit` begins 0, 9, 23, 48, 82 and continues '
       '`b + ⌊(13(⌊b/4⌋+1)+10)/2⌋`, so 223 and 592 (`Span.periodLimit`, `Span.firstLimits`). Any interval from `T` '
       'ending at a white date where the eastern neighbour breaks the period obeys the same bound in its own '
       'white count (`Span.segmentLimit`). Three whites give `p ≤ 47` (`ThreeWhites.period47`). If `k = 1` or '
       '`p > 9 + Span.limit (k−1)` (`threshold`, `bands`), `p` is the least eventual period from any onset '
       '(`least`). From `T+p` the western neighbour is then constant on every phase but one, which is white. For '
       'every positive multiple `h` of `p`, every white-date change of the eastern neighbour at lag `h` lies on '
       'that phase, and arbitrarily late ones occur there, with the western neighbour changing too (`single`, '
       '`active`, `uniquePhase`). For the single seed\'s centre with `p > 1`, every return to that phase from '
       '`T+p` on is a refined white phase of `Rule30ExitPhase` at stride `p`, in one of its two nontrivial cases '
       '(`Exit.exitAtSparse`). Contributed by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI) as Rule 30 '
       'Prize submission [' + pid + '](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/' + pid
       + '). | `Span.segmentLimit`, `Span.periodLimit`, `ThreeWhites.period47`, `threshold`, `least`, '
       '`uniquePhase`, `Exit.exitAtSparse` |\n')
cells = ROW.rstrip('\n').split(' | ')
assert len(cells) == 4 and all('|' not in c for c in cells[1:3]), 'a pipe inside a cell'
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

"""Write the portal source from the kit form, for the verifier's kit 5fb5915 (after the S61 script).

usage: python3 -I portal_form.py KIT_MODULES_DIR > Rule30Submission.lean
KIT_MODULES_DIR is lean/Ruliology/CellularAutomata of a kit checkout at cfece340. The verifier's kit lacks four of the
modules used. The declarations of them that the headlines reach are carried byte for byte in source order, in nested
namespaces of the same names. Rule30Strikes itself is carried whole.
"""
import pathlib, re, sys
K = pathlib.Path(sys.argv[1]); HERE = pathlib.Path(__file__).resolve().parent
CARRY = [
 ('Rule30RootedWhiteReturns', 'white diagonals followed by black ones, beyond any depth',
  'open Rule30AgedLeftDiagonals\nopen Rule30LeftUnbounded (code code_lt code_inj pigeonhole)',
  'Column ProfilePair z sig back back_zero back_sig sig_pos distinct period_code two_code escapes_clock first_at '
  'white_flip first_clock_loss unbounded_anchors'),
 ('Rule30RecurrentStrip', 'a common clock of a prefix', 'open Rule30AgedLeftDiagonals Rule30RootedWhiteReturns', 'Clock'),
 ('Rule30RelaxedWindows', 'a clock for every prefix', 'open Rule30RecurrentStrip Rule30RootedWhiteReturns', 'PrefixClocks'),
 ('Rule30ClockReach', 'the recurrent copy of a settled left side',
  'open Rule30AgedLeftDiagonals Rule30RelaxedWindows', 'liftClock recurrent_copy'),
]
HEAD = re.compile(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([^\s:({\[]+)')


def carry(mod, opens, names):
    s = (K / f'{mod}.lean').read_text(); want = names.split(); out = []
    heads = list(HEAD.finditer(s))
    def start(m):
        i = m.start()
        return s.rindex('/--', 0, i) if s[:i].endswith('-/\n') else i
    for k, m in enumerate(heads):
        if m.group(1) not in want: continue
        want.remove(m.group(1))
        e = start(heads[k + 1]) if k + 1 < len(heads) else len(s)
        t = s[start(m):e]
        t = re.split(r'\n\n(?=\S)', t)[0]  # the declaration ends at a blank line before column 0
        out.append(t.rstrip())
    assert not want, (mod, want)
    return f'namespace {mod}\n{opens}\n\n' + '\n\n'.join(out) + f'\n\nend {mod}'


mine = (HERE / 'kit/Rule30Strikes.lean').read_text()
mine = mine[mine.index('/-!'):].replace('@[expose] public section\n', '').replace('Ruliology.CellularAutomata.Rule30Strikes', 'Rule30Strikes')
parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {m} -/\n\n" + carry(m, o, n)
         for m, what, o, n in CARRY]
out = '''import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LightCone

set_option autoImplicit false

namespace Rule30Submission
open Ruliology.CellularAutomata

''' + '\n\n'.join(parts) + '\n\n' + mine.rstrip() + '\n\nend Rule30Submission\n'
assert '"' not in out and '\\' not in out
sys.stdout.write(out)

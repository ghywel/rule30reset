"""claudeM5 (S61 assembly): derive the portal source Rule30Submission.lean from the kit form, for the verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH PIN_LEAN_DIR > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout at the S61 kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by reach.lean), and PIN_LEAN_DIR that of the verifier's kit. The declarations reached
that the verifier's kit lacks are carried byte for byte in source order, in nested namespaces of the same names, each with the opens
its declarations need. Rule30LagTwoStrips is carried whole.
"""
import os, re, sys, collections
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
CARRY = [  # module, what, opens
 ('Rule30AntitheticGreenAndTauberian', 'the spin of a colour', ''),
 ('Rule30SourceObservables', 'the indicator of a colour', ''),
 ('Rule30RootedWhiteReturns', 'a clock some wheel never takes up',
  'open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals\n'
  'open Ruliology.CellularAutomata.Rule30LeftUnbounded (code code_lt code_inj pigeonhole)'),
 ('Rule30LeftAntiPeriod', 'the law after a white diagonal, for any recurrence', ''),
 ('Rule30WesternCut', 'doublings and their clocks',
  'open Rule30Jen Rule30Prize Rule30Realization Rule30FiniteDiagonals\n'
  'open Rule30AgedLeftDiagonals (Recurrence PeriodFrom period_mono period_mul uniform_period Ld_recurrence)\n'
  'open Rule30P2Bridge (sumTo sumTo_add sumTo_congr)\n'
  'open Rule30LeftReset (reset_periodic)\n'
  'open Rule30LeftAntiPeriod (white_period_or_antiperiodic post_white_complement)'),
]
GEN = re.compile(r'\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|congr_simp|induct)(\b|_)|\._')
reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, n = l.split()
    m = m.replace('Ruliology.CellularAutomata.', ''); n = n.replace('Ruliology.CellularAutomata.', '')
    if not GEN.search(n): reach[m].add(n[len(m) + 1:])
HEAD = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|def|abbrev|structure|inductive) ([^\s:({\[]+)")


def carry(mod, opens):
    s = open(K + mod + '.lean').read()
    pin = open(PIN + mod + '.lean').read() if os.path.exists(PIN + mod + '.lean') else ''
    have = {m.group(1) for m in HEAD.finditer(pin)}
    want = set(reach[mod]) - have; out = []
    heads = list(HEAD.finditer(s))
    for k, m in enumerate(heads):
        if m.group(1) not in want: continue
        i = m.start()
        if s[:i].endswith('-/\n'): i = s.rindex('/--', 0, i)
        e = s.find('\n\n', m.start()); e = e if e > 0 else len(s)
        if k + 1 < len(heads):
            n = heads[k + 1].start()
            if s[:n].endswith('-/\n'): n = s.rindex('/--', 0, n)
            e = min(e, n)
        out.append(s[i:e].rstrip()); want.discard(m.group(1))
    assert not want, (mod, want)
    head = f'namespace {mod}' + ('\n' + opens if opens else '')
    return f'{head}\n\n' + '\n\n'.join(out) + f'\n\nend {mod}'


def whole(mod):
    s = open(K + mod + '.lean').read()
    s = s[s.index('/-!'):]
    return s.replace('\n@[expose] public section\n', '').replace('namespace Ruliology.CellularAutomata.', 'namespace ') \
        .replace('end Ruliology.CellularAutomata.', 'end ').rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod, op)}"
         for mod, what, op in CARRY]
out = f'''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization (evol)

{chr(10).join(p + chr(10) for p in parts)}
{whole('Rule30LagTwoStrips')}

end Rule30Submission
'''
sys.stdout.write(out)
print('quotes', out.count('"'), 'backslashes', out.count('\\'), 'bytes', len(out.encode()), file=sys.stderr)

"""claudeM5 (S59 assembly): derive the portal source Rule30Submission.lean from the kit form, for the verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_CLONE REV > Rule30Submission.lean
REV is the S59 kit commit. The verifier's kit lacks Rule30AntitheticGreenAndTauberian, Rule30RootedWhiteReturns,
Rule30ClockReach and three lemmas of Rule30LeftAntiPeriod, so the declarations the proof reaches in them are carried
byte for byte, in nested namespaces of the same names.
"""
import re, subprocess, sys
D = 'lean/Ruliology/CellularAutomata/'


def show(m):
    return subprocess.check_output(['git', '-C', sys.argv[1], 'show', f'{sys.argv[2]}:{D}{m}.lean'], text=True)


def decl(s, name):
    """the declaration NAME with its docstring, up to the blank line after it"""
    m = re.search(rf'(?m)^(?:private )?(?:theorem|def|abbrev) {name}\b', s); i = m.start()
    if s[:i].endswith('-/\n'):
        i = s.rindex('/--', 0, i)
    return s[i:s.index('\n\n', m.start())]


g, w, c = show('Rule30AntitheticGreenAndTauberian'), show('Rule30RootedWhiteReturns'), show('Rule30WesternCut')
l, k = show('Rule30LeftAntiPeriod'), show('Rule30ClockReach')
law = '\n\n'.join(decl(l, n) for n in ('per_down', 'per_down_all', 'post_white_complement'))
reach = '\n\n'.join(decl(k, n) for n in ('Prefix', 'periodStep'))
green = '\n\n'.join(decl(g, n) for n in ('spinValP2', 'altSignP2', 'nullDefect', 'rayDefect', 'spin_step', 'spin_ray',
                    'nullDefect_natAbs_le_one', 'rayDefect_natAbs_le', 'altSignP2_natAbs', 'altSignP2_add', 'altSignP2_even'))
white = (w[w.index('abbrev Column'):w.index('theorem rooted_white_count')])
white = white[:white.rindex('\n\n')] + '\n\n' + w[w.index('private theorem two_code'):w.index('private theorem first_at')].rstrip()
doc = c[c.index('/-!'):c.index('-/') + 3]
body = c[c.index('open Rule30Jen'):c.rindex('end Ruliology')].rstrip()
out = f'''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

{doc}
set_option autoImplicit false

namespace Rule30Submission

/-! ### Carried from the kit, newer than the verifier's commit: the ray identity of Rule30AntitheticGreenAndTauberian
by G. P. J. W. Quint and Gemini, stated here for every row -/

namespace Rule30AntitheticGreenAndTauberian
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization (evol)

{green}

end Rule30AntitheticGreenAndTauberian

/-! ### Carried from the kit, newer than the verifier's commit: Rule30RootedWhiteReturns -/

namespace Rule30RootedWhiteReturns
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
open Ruliology.CellularAutomata.Rule30LeftUnbounded (code code_lt code_inj pigeonhole)

{white}

end Rule30RootedWhiteReturns

/-! ### Carried from the kit, newer than the verifier's commit: the descent of
periods and the law after a white diagonal, for any recurrence, from Rule30LeftAntiPeriod. The single-seed laws are by
G. P. J. W. Quint and Gemini -/

namespace Rule30LeftAntiPeriod

{law}

end Rule30LeftAntiPeriod

/-! ### Carried from the kit, newer than the verifier's commit: how a clock crosses one wheel, from Rule30ClockReach -/

namespace Rule30ClockReach
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

{reach}

end Rule30ClockReach

/-! ### The settled western wheels -/

open Ruliology.CellularAutomata
{body}

end Rule30Submission
'''
assert '"' not in out and '\\' not in out
sys.stdout.write(out)

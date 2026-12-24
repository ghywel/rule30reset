"""Writes the two checked forms from Rule30WesternCut.lean, the shared source.
kit/Rule30WesternCut.lean  uses the catalogue's spinValP2 and altSignP2 and adds the two comparison lemmas.
Rule30Submission.lean      for the verifier's commit, which predates two modules the proof uses."""
import re, subprocess, sys, pathlib
here=pathlib.Path(__file__).parent; repo=pathlib.Path(sys.argv[1])  # a clone of Rule30PrizeKit
s=(here/'Rule30WesternCut.lean').read_text()
def cut(s,a,b): i=s.index(a); return s[:i]+s[s.index(b,i):]
# kit form
k=cut(s,'/-- `+1` for black, `-1` for white. -/','/-- `f n = o(n)`')
k=re.sub(r'\bspin\b','spinValP2',k); k=re.sub(r'\balt\b','altSignP2',k)
k=k.replace('public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod','public import Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian\npublic import Ruliology.CellularAutomata.Rule30LeftAntiPeriod')
k=k.replace('open Rule30P2Bridge (','open Rule30AntitheticGreenAndTauberian (spinValP2 altSignP2 nullDefectP2 rayDefectSumP2)\nopen Rule30P2Bridge (')
k=k.replace('/-! ### Problem 2 -/\n','''/-! ### Problem 2 -/

/-- On the single seed the two charges are those of `Rule30AntitheticGreenAndTauberian`. -/
theorem rayDefect_seed (t : Nat) (p : Int) (m : Nat) :
    rayDefect seed t p m = rayDefectSumP2 t p m := by
  induction m generalizing t p with
  | zero => rfl
  | succ m ih =>
    simp only [rayDefect, rayDefectSumP2]
    rw [ih]; simp only [nullDefect, nullDefectP2, evol_seed]
''')
(here/'kit').mkdir(exist_ok=True); (here/'kit/Rule30WesternCut.lean').write_text(k)
# portal form
r=subprocess.run(['git','-C',str(repo),'show',sys.argv[2]+':lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean'],capture_output=True,text=True,check=True).stdout
body=cut(r[r.index('abbrev Column'):r.index('private theorem first_at')],'/-- Distinct white interfaces','private theorem two_code').rstrip()
p=s[s.index('/-! ### Sums and signs -/'):s.rindex('\nend Ruliology')]
doc=s[s.index('/-!'):s.index('-/')+2]; opens=s[s.index('open Rule30Jen'):s.index('/-! ### Sums and signs -/')]
out='''import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

'''+doc+'''

namespace Rule30Submission

/-! ### Carried from the catalogue module Rule30RootedWhiteReturns, newer than this commit -/

namespace Rule30RootedWhiteReturns
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
open Ruliology.CellularAutomata.Rule30LeftUnbounded (code code_lt code_inj pigeonhole)

'''+body+'''

end Rule30RootedWhiteReturns

open Ruliology.CellularAutomata
'''+opens+p+'\n\nend Rule30Submission\n'
assert '"' not in out and '\\' not in out
(here/'Rule30Submission.lean').write_text(out)

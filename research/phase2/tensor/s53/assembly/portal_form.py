"""The portal source of S53 from the kit git objects and assembly/Rule30Settling.lean. No network or posting.

This is proposal/portal_form.py (R353) with one more kit excerpt, Cappallo's pre_agree_left. `src` is now this
directory, so it reads the module with the edge window added.
usage: python3 -I portal_form.py KIT_CLONE > Rule30Submission.lean
"""
import subprocess
import sys
from pathlib import Path

src = Path(__file__).resolve().parent
main = '89a5cce47c98980d9b0cf29176bb81c6856790dd'


def read(tag, name):
    path = 'lean/Ruliology/CellularAutomata/Rule30' + name + '.lean'
    return subprocess.check_output(['git', '-C', sys.argv[1], 'show', tag + ':' + path],
                                   text=True).splitlines()


def include(name, author, *spans, tag=main, opens=None):
    lines = read(tag, name)
    print(f'\n/- Rule30{name} ({author}), kit {tag[:7]}, lines {spans}. -/')
    if opens:
        print('namespace Rule30Submission.Rule30' + name)
        print(opens)
    for a, b in spans:
        print('\n'.join(lines[a-1:b]).replace('namespace Ruliology.CellularAutomata.', 'namespace Rule30Submission.'))
    print('end Rule30Submission.Rule30' + name)


print('''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30FiniteConfigs
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30WhiteEnd

/-! Eastern completions. Compatibility version for the older verifier.
The named kit excerpts below supply lemmas unavailable at that revision.
The new classification starts in namespace Rule30Settling. -/
open Ruliology.CellularAutomata''')

include('AlternatingPreimageSync', 'Molina', (13, 14), (16, 165))
include('CheckerboardLock', 'Cappallo', (97, 98), (107, 108), (202, 214),
        opens='open Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Realization')
include('MultiStrainHealing', 'Quint', (24, 29), (31, 238))
include('InverseSpatialPeriod', 'Lowry', (25, 166))
include('PeriodicPreimageDepth', 'Molina', (14, 133))
include('PeriodicRightPreimage', 'Molina', (339, 345), opens='open Rule30Jen Rule30Realization')
include('VacuumGapAncestry', 'bair82', (24, 127), (175, 295))
print('''
namespace Rule30Submission.Shifts
open Rule30Realization
def shiftConfig (x : Int → Bool) (i : Int) : Int → Bool := fun p => x (p + i)
theorem evol_shiftConfig (x : Int → Bool) (i : Int) :
    ∀ (t : Nat) (p : Int), evol (shiftConfig x i) t p = evol x t (p + i) :=
  fun t p => (Rule30ZeroBoundaryBarriers.evol_shift_all (x:=shiftConfig x i) (x':=x) (d:=i) (fun _ => rfl) t p).symm
end Rule30Submission.Shifts
''')
body = (src/'Rule30Settling.lean').read_text()
body = body.split('@[expose] public section', 1)[1]
a = body.index('      have per : Period x (3*2^n) := fun i =>')
b = body.index('      exact Or.inr', a)
# The slab lemma already needed for the half-line handles the whole line too.
body = body[:a] + '''      have per : Period x (3*2^n) := by
        intro i
        let p := 3*2^n
        let l := i-((n+1:Nat):Int)
        let r := i+3*(p:Int)+n
        have g := Rule30VacuumGapAncestry.black_slab_periodic_ancestry x (n+1) l r
          (fun j _ _ => h j) n (by omega) (by unfold l r p; omega) i
          (by unfold l;omega) (by unfold r p;omega)
        rw [Nat.sub_self] at g
        exact g
''' + body[b:]
# WhiteEnd is present in the pinned kit and can be imported directly.
print(body.replace('Ruliology.CellularAutomata.Rule30Settling', 'Rule30Submission.Rule30Settling')
          .replace('open Rule30FiniteConfigs (shiftConfig', 'open Shifts (shiftConfig').rstrip())

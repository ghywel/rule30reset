"""Build a compatibility preview from the kit git objects. No network or posting."""
import subprocess
import sys
from pathlib import Path

src = Path(__file__).resolve().parent
main, pin = '89a5cce', '5fb591588cfa869bfdc47946799b5ddd70a903d1'


def read(tag, name):
    path = 'lean/Ruliology/CellularAutomata/Rule30' + name + '.lean'
    return subprocess.check_output(['git', '-C', sys.argv[1], 'show', tag + ':' + path],
                                   text=True).splitlines()


def include(name, author, *spans, tag=main, opens=None):
    lines = read(tag, name)
    print(f'\n/- Rule30{name} ({author}), kit {tag[:7]}, lines {spans}. -/')
    if opens:
        print('namespace Ruliology.CellularAutomata.Rule30' + name)
        print(opens)
    for a, b in spans:
        print('\n'.join(lines[a-1:b]))
    print('end Ruliology.CellularAutomata.Rule30' + name)


print('''module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30WhiteEnd

/-! Eastern completions. Compatibility version for the older verifier.
The named kit excerpts below supply lemmas unavailable at that revision.
The new classification starts in namespace Rule30Settling. -/
@[expose] public section''')

include('AlternatingPreimageSync', 'Molina', (13, 14), (16, 165))
include('MultiStrainHealing', 'Quint', (24, 29), (31, 238))
include('InverseSpatialPeriod', 'Lowry', (25, 166))
include('PeriodicPreimageDepth', 'Molina', (14, 133))
include('PeriodicRightPreimage', 'Molina', (339, 345), opens='open Rule30Jen Rule30Realization')
include('VacuumGapAncestry', 'bair82', (24, 127), (175, 295))
print('''
namespace Ruliology.CellularAutomata.Rule30FiniteConfigs
open Rule30Realization
def shiftConfig (x : Int → Bool) (i : Int) : Int → Bool := fun p => x (p + i)
theorem evol_shiftConfig (x : Int → Bool) (i : Int) :
    ∀ (t : Nat) (p : Int), evol (shiftConfig x i) t p = evol x t (p + i) :=
  fun t p => (Rule30ZeroBoundaryBarriers.evol_shift_all (x:=shiftConfig x i) (x':=x) (d:=i) (fun _ => rfl) t p).symm
end Ruliology.CellularAutomata.Rule30FiniteConfigs
''')
body = subprocess.check_output([sys.executable, src/'assemble.py'], text=True)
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
print(body)

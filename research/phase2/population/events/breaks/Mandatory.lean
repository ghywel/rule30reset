module

public import Finish

/-! If the upcoming interruption date is known, one active transition
already suffices to identify a compulsory site from the present triple. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen

/-- If the endpoints differ, choose the white endpoint. If they agree,
choose the centre. True in this mask denotes the chosen column. -/
def compulsory (a : Triple) : Triple :=
  if a.1 == a.2.2 then (false,true,false) else (!a.1,false,!a.2.2)

private theorem local_case (w c e a b l r : Bool) :
    let s := (w,c,e)
    let v := (a,rule w c e,b)
    let u := (rule l a v.2.1,rule a v.2.1 b,rule v.2.1 b r)
    active s v = true → active v u = false →
      (if v = (false,false,false) then (emptyMask v u).2.1 = true
       else emptyMask v u = compulsory v) := by
  decide +kernel +revert

/-- After one active transition, the next interruption is localised
exactly by the present triple unless it is 000, when C always breaks. -/
theorem compulsory_site {x : History} {t : Nat} {j : Int} (law : Law x)
    (prior : active (triple x t j) (triple x (t+1) j) = true)
    (now : active (triple x (t+1) j) (triple x (t+2) j) = false) :
    let v := triple x (t+1) j
    let z := emptyMask v (triple x (t+2) j)
    if v = (false,false,false) then z.2.1 = true else z = compulsory v := by
  have h := local_case (x t j) (x t (j+1)) (x t (j+2)) (x (t+1) j)
    (x (t+1) (j+2)) (x (t+1) (j-1)) (x (t+1) (j+3))
  unfold Law at law
  simp only [triple, law, Int.add_sub_cancel, Int.sub_add_cancel,show j+1+1=j+2 by omega,
    show j+2-1=j+1 by omega,show j+2+1=j+3 by omega,show j+3-1=j+2 by omega]
    at h prior now ⊢
  exact h prior now

/-- Simultaneous interruptions at both endpoints force the centre too,
provided all three events on the preceding transition were active. -/
theorem no_outer_pair {x : History} {t : Nat} {j : Int} (law : Law x)
    (prior : active (triple x t j) (triple x (t+1) j) = true) :
    emptyMask (triple x (t+1) j) (triple x (t+2) j) ≠ (true,false,true) := by
  have test : ∀ (w c e a b l r : Bool), active (w,c,e) (a,rule w c e,b) = true →
      emptyMask (a,rule w c e,b) (l,rule a (rule w c e) b,r) ≠ (true,false,true) := by decide +kernel
  have h := test (x t j) (x t (j+1)) (x t (j+2)) (x (t+1) j) (x (t+1) (j+2))
    (x (t+2) j) (x (t+2) (j+2))
  simp only [triple,law t (j+1),law (t+1) (j+1), Int.add_sub_cancel,show j+1+1=j+2 by omega] at prior ⊢
  exact h prior

end Ruliology.CellularAutomata.Rule30EventWords

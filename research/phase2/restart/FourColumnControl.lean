import RepeatBand
import Ruliology.CellularAutomata.Rule30Realization

/-! An unrestricted western half can maintain the four-column assignment
1001 forever, for each initial eastern tail. The driver chooses the next
bit at column zero from the current row, using just sites one to five. -/
namespace PhaseTwo.FourColumnControl

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open PhaseTwo.RepeatBand

def State (a b c d e : Bool) : Bool :=
  [3,4,14,18,20,22,30].contains
    (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat)

private def drive (b c d e z : Bool) := b && c && d && (e || z)

private theorem invariant : ∀ a b c d e z : Bool, State a b c d e = true →
    let a' := drive b c d e z
    let b' := rule a b c
    let c' := rule b c d
    let d' := rule c d e
    let e' := rule d e z
    State a' b' c' d' e' = true ∧
      ¬(a=true ∧ a'=true) ∧ ¬(b=false ∧ b'=false) ∧
      ¬(c=false ∧ c'=false) ∧ ¬(d=true ∧ d'=true) := by decide

private def half (R : Int → Bool) : Nat → Nat → Bool
  | 0,n => R n
  | t+1,0 => drive (half R t 1) (half R t 2) (half R t 3) (half R t 4) (half R t 5)
  | t+1,n+1 => rule (half R t n) (half R t (n+1)) (half R t (n+2))

/-- For each admitted initial prefix, every prescribed nonnegative half-row
has a whole-line extension that permanently misses a repeat at all four
sites. No assumption is made on the constructed western half. -/
theorem realize_mask {R : Int → Bool} (start : State (R 0) (R 1) (R 2) (R 3) (R 4)=true) :
    ∃ x : Int → Bool, (∀ p, 0≤p → x p=R p) ∧ AvoidsMask (evol x) 4 0 9 0 := by
  let c := fun t => half R t 0
  let x := conf R c
  have center := (realize R c).2
  have initial (p : Int) (hp : 0≤p) : x p=R p := by
    by_cases pos : 1≤p
    · exact (realize R c).1 p pos
    · have h : p=0 := by omega
      subst p
      exact center 0
  have agreesHalf (t n : Nat) : evol x t n=half R t n := by
    induction t generalizing n with
    | zero => exact initial _ (by omega)
    | succ t ih =>
      cases n with
      | zero => exact center (t+1)
      | succ n =>
        change rule (evol x t ((n+1:Nat)-1)) (evol x t (n+1:Nat)) (evol x t ((n+1:Nat)+1:Int)) = _
        rw [show ((n+1:Nat)-1:Int)=n by omega,show ((n+1:Nat)+1:Int)=(n+2:Nat) by omega,
          ih n,ih (n+1),ih (n+2)]
        rfl
  have live (t : Nat) : State (half R t 0) (half R t 1) (half R t 2)
      (half R t 3) (half R t 4)=true := by
    induction t with
    | zero => exact start
    | succ t ih => exact (invariant _ _ _ _ _ (half R t 5) ih).1
  refine ⟨x,initial,?_⟩
  intro j t _ pair
  simp only [Int.zero_add,agreesHalf] at pair
  have no := (invariant _ _ _ _ _ (half R t 5) (live t)).2
  have small := j.isLt
  rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 by omega) with h|h|h|h <;> rw [h] at pair
  · exact no.1 pair
  · exact no.2.1 pair
  · exact no.2.2.1 pair
  · exact no.2.2.2 pair

theorem arbitrary_tail (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ p, 5≤p → x p=R p) ∧ AvoidsMask (evol x) 4 0 9 0 := by
  let init := fun p : Int => if p<5 then decide (p=0 ∨ p=1) else R p
  obtain ⟨x,agrees,avoids⟩ := realize_mask (R:=init) (by rfl)
  exact ⟨x,fun p hp => (agrees p (by omega)).trans (ite_eq_right (by omega)),avoids⟩

end PhaseTwo.FourColumnControl

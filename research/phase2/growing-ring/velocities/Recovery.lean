import Speed
import Ruliology.CellularAutomata.Rule30PreimageResetLanguage

/-! A phase-independent recovery guarantee for a protected interval on a ring or line. -/
namespace Rifts
open Ruliology.CellularAutomata Rule30Realization Rule30SuperluminalWaves
open Rule30PreimageResetLanguage (physical_reset_join resetPattern ContainsReset)

private theorem within (z : Int) : ∃ i : Fin 17,
    W (z+i.val) = false ∧ W (z+i.val+1) = true ∧ W (z+i.val+2) = false := by
  have h : ∀ q : Fin 31, ∃ i : Fin 17,
      W (q.val+(i.val:Int)) = false ∧ W (q.val+(i.val:Int)+1) = true ∧
      W (q.val+(i.val:Int)+2) = false := by decide +kernel
  obtain ⟨i,h1,h2,h3⟩ := h ⟨(z%31).toNat,by omega⟩
  have eq (v : Int) : W (z+v) = W (((z%31).toNat:Int)+v) := by
    unfold W
    rw [Int.toNat_of_nonneg (show 0 ≤ z%31 by omega)]
    conv => rhs; rw [Int.add_emod,Int.emod_emod]
    rw [Int.add_emod z v]
  refine ⟨i,?_,?_,?_⟩
  · rw [eq]; exact h1
  · rw [Int.add_assoc,eq,←Int.add_assoc]; exact h2
  · rw [Int.add_assoc,eq,←Int.add_assoc]; exact h3

private theorem decode (x y : Row) (t : Nat) (e : evol x (t+1) = evol y (t+1))
    (j l : Int) (h : j+2 ≤ l)
    (a : evol x (t+1) l = false) (b : evol x (t+1) (l+1) = true)
    (c : evol x (t+1) (l+2) = false) : evol x t j = evol y t j := by
  let d := -l-2
  have reset : ContainsReset ((List.range 4).map (fun i : Nat =>
      Rule30AlternatingPreimageSync.west x (t+1) (d+i))) := by
    refine ⟨[],[],0,Rule30AlternatingPreimageSync.west x (t+1) (d+3),?_⟩
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp [resetPattern,Rule30AlternatingPreimageSync.west,d]
    all_goals simp [show -(-l-2) = l+2 by omega,show -(-l-2+1) = l+1 by omega,
      a,b,c]
  have u := congrArg Prod.snd (physical_reset_join x y t t d 4
    (by intro i; unfold Rule30AlternatingPreimageSync.west; rw [e]) reset (l+2-j).toNat (by omega))
  simp only [Rule30AlternatingPreimageSync.west,show -(d+((l+2-j).toNat:Int)) = j by unfold d; omega] at u
  exact u

/-- Arbitrarily far to the right there are intact copies of H consecutive letters.
Their spacings, phases and intervening bits need not have any pattern. -/
def Copies (x : Row) (H : Nat) : Prop :=
  ∀ w : Int, ∃ a s : Int, w ≤ a ∧ ∀ j : Int, a ≤ j → j < a+H → x j = W (j+s)

theorem recover {x y : Row} {H t : Nat} (copies : Copies x H)
    (time : 17*t+46+13*18 < 13*H) (e : evol x t = evol y t) : x = y := by
  induction t with
  | zero => exact e
  | succ t ih =>
    refine ih (by omega) (funext fun j => ?_)
    obtain ⟨a,s,lo,h⟩ := copies (j+2)
    let u : Int := a+↑(t+1)
    let phase : Int := u+s+17*↑(t+1)
    obtain ⟨i,h1,h2,h3⟩ := within phase
    have keep (v : Int) (l : u ≤ v) (r : v ≤ u+18) :
        evol x (t+1) v = W (v+s+17*↑(t+1)) := by
      exact shadow h (by unfold u at *; omega) (by unfold u at *; omega)
    apply decode x y t e j (u+i.val) (by unfold u; omega)
    · rw [keep _ (by omega) (by omega),show u+i.val+s+17*↑(t+1) = phase+i.val by unfold phase; omega]
      exact h1
    · rw [keep _ (by omega) (by omega),show u+i.val+1+s+17*↑(t+1) = phase+i.val+1 by unfold phase; omega]
      exact h2
    · rw [keep _ (by omega) (by omega),show u+i.val+2+s+17*↑(t+1) = phase+i.val+2 by unfold phase; omega]
      exact h3

/-- No competing history, even if it has a different period or no period at all. -/
theorem recover_ring {x y : Row} {H t n : Nat} {a s : Int}
    (positive : 0 < n) (ring : ∀ j : Int, x (j+n) = x j)
    (block : ∀ j : Int, a ≤ j → j < a+H → x j = W (j+s))
    (time : 17*t+46+13*18 < 13*H) (e : evol x t = evol y t) : x = y := by
  refine recover (H := H) ?_ time e
  intro w
  let c := (w-a).toNat
  let b := ((c*n : Nat) : Int)
  have ge : w ≤ a+b := by
    have := Nat.mul_le_mul_left c positive
    unfold b c at *
    omega
  refine ⟨a+b,s-b,ge,?_⟩
  intro j hl hr
  have r : x (j-b+b) = x (j-b) := evol_periodic ring c 0 (j-b)
  rw [show j-b+b=j by omega] at r
  rw [r,block _ (by omega) (by omega),show j-b+s=j+(s-b) by omega]

end Rifts

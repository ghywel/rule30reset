import Ruliology.CellularAutomata.Rule30FrontLaw

/-! Verify which parent searches in the free-seed front start strictly east of
the origin through depth 41. The table certifies lower bounds only; no finite
search can certify that an infinite parent tail stays white. -/

namespace DrivenWest.Audit
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30FrontLaw (frontBound frontBound_reset frontBound_white)
open Ruliology.CellularAutomata.Rule30Diagonals (D D_zero D_one D_step)

private def packed : Nat → Nat
  | 0 => 1
  | t+1 => let v := packed t; (v <<< 2) ^^^ ((v <<< 1) ||| v)

private theorem packed_spec (t : Nat) : ∀ j, (packed t).testBit j = D j t := by
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => decide
    | succ j =>
      have hb : (1 : Nat).testBit (j+1) = false := by
        cases eq : (1 : Nat).testBit (j+1) with
        | false => rfl
        | true => have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp eq; omega
      simp [packed,D,Rule30Jen.cell,hb, show (j : Int)+1 ≠ 0 by omega]
  | succ t ih =>
    intro j
    rcases j with _ | j
    · have base := ih 0
      simpa [packed,D_zero] using base
    rcases j with _ | j
    · simp [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,ih,D_zero,D_one]
    · rw [D_step]
      simp [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,ih]

private def lower (j : Nat) : Nat := ([0,1,2,2,4,5,6,8,8,9,10,12,15,16,17,18,20,21,24,26,
  27,29,30,32,33,36,37,38,39,39,41,42,44,46,48,49,54,56,58,59,63,67] : List Nat)[j]?.getD 0

private def Valid (j : Nat) : Prop :=
  let m := max (lower j) (lower (j+1))
  let v := lower (j+2)
  v ≤ m ∨ ((packed (v-1)).testBit (j+1) = true ∧
    ∀ r : Fin (v-1-m), (packed (m+r.val)).testBit (j+1) = false)

private instance (j : Nat) : Decidable (Valid j) := by unfold Valid; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem valid_table : ∀ j : Fin 40, Valid j.val := by decide

private theorem front_ge (j : Nat) : max (frontBound j) (frontBound (j+1)) ≤ frontBound (j+2) := by
  by_cases h : ∃ u, max (frontBound j) (frontBound (j+1)) ≤ u ∧ D (j+1) u = true
  · obtain ⟨u,hu,_,_,eq⟩ := frontBound_reset h
    omega
  · rw [frontBound_white h]
    exact Nat.le_refl _

private theorem checked (j : Nat) (hj : j < 40) (a : lower j ≤ frontBound j)
    (b : lower (j+1) ≤ frontBound (j+1)) : lower (j+2) ≤ frontBound (j+2) := by
  let m := max (lower j) (lower (j+1))
  let s := max (frontBound j) (frontBound (j+1))
  let v := lower (j+2)
  have ms : m ≤ s := by dsimp [m,s]; omega
  have base : s ≤ frontBound (j+2) := front_ge j
  have cert : v ≤ m ∨ ((packed (v-1)).testBit (j+1) = true ∧
      ∀ r : Fin (v-1-m), (packed (m+r.val)).testBit (j+1) = false) := valid_table ⟨j,hj⟩
  change v ≤ _
  rcases cert with le | ⟨black,whites⟩
  · omega
  by_cases vs : v ≤ s
  · omega
  have hit : ∃ u, s ≤ u ∧ D (j+1) u = true :=
    ⟨v-1,by omega,(packed_spec _ _).symm.trans black⟩
  obtain ⟨u,hu,lit,_,eq⟩ := frontBound_reset hit
  change s ≤ u at hu
  by_cases low : u < v-1
  · obtain off : u-m < v-1-m := by omega
    have white := whites ⟨u-m,off⟩
    change (packed (m+(u-m))).testBit (j+1) = false at white
    rw [show m+(u-m) = u by omega, packed_spec, lit] at white
    contradiction
  · omega

private theorem bound : ∀ j, j ≤ 41 → lower j ≤ frontBound j
  | 0, _ => by decide
  | 1, _ => by decide
  | j+2, hj => checked j (by omega) (bound j (by omega)) (bound (j+1) (by omega))

/-- The queried parent of $(j+2)$ is at depth j+1. Through output depth 41 the
only search starting before that parent reaches the origin is frontBound 4. -/
theorem only_four (j : Nat) (hj : j+2 ≤ 41) :
    max (frontBound j) (frontBound (j+1)) < j+1 ↔ j+2=4 := by
  have numeric : ∀ u : Fin 40, u.val+2 ≠ 4 →
      u.val+1 ≤ max (lower u.val) (lower (u.val+1)) := by decide
  constructor
  · intro early
    apply Classical.byContradiction
    intro neq
    have num := numeric ⟨j,by omega⟩ neq
    change j+1 ≤ max (lower j) (lower (j+1)) at num
    have := bound j (by omega)
    have := bound (j+1) (by omega)
    omega
  · intro eq
    obtain rfl : j = 2 := by omega
    rw [Rule30FrontLaw.frontBound_two, Rule30FrontLaw.frontBound_three]
    decide

end DrivenWest.Audit

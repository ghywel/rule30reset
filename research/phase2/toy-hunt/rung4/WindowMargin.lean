import Carpet
import DrivenWest

/-! Any fixed deficit from doubling is eventually too small for two adjacent
periodic windows on a single-seed Rule 30 west, whatever drives the east. -/

namespace Rung4

open Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips (History Law Match leftEnd)
open Carpet (West Window)

def moving (h : History) (t : Nat) (i : Int) := h t (i - t)

theorem movingWest {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0)) :
    RungFour.West (moving h) := by
  have step (t : Nat) (i : Int) (hi : i ≤ (t : Int) + 1) :
      moving h (t+1) i = Ruliology.CellularAutomata.Rule30Jen.rule
        (moving h t (i-2)) (moving h t (i-1)) (moving h t i) := by
    unfold moving
    rw [law _ _ (by omega)]
    congr 1 <;> congr 1 <;> omega
  have dark (t : Nat) : ∀ i : Int, i < 0 → moving h t i = false := by
    induction t with
    | zero => intro i hi; simpa [moving, show i ≠ 0 by omega] using seed i (by omega)
    | succ t ih =>
      intro i hi
      rw [step _ _ (by omega), ih _ (by omega), ih _ (by omega), ih i hi]
      rfl
  refine ⟨step, dark, ?_⟩
  intro t
  induction t with
  | zero => simpa [moving] using seed 0 (by omega)
  | succ t ih =>
    rw [step _ _ (by omega), dark _ _ (by decide), dark _ _ (by decide), ih]
    rfl

private theorem finite_bound (f : Nat → Nat) (n : Nat) :
    ∃ B, ∀ q ≤ n, f q ≤ B := by
  induction n with
  | zero =>
    exact ⟨f 0, fun q hq => (Nat.eq_zero_of_le_zero hq) ▸ Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨B, hb⟩ := ih
    exact ⟨max B (f (n+1)), by
      intro q hq
      by_cases h : q ≤ n
      · have := hb q h; omega
      · obtain rfl : q = n+1 := by omega
        exact Nat.le_max_right ..⟩

/-- The lower bound on the deficit grows beyond every fixed margin. -/
theorem window_margin {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 1 a b p → Window h 0 a b p →
      b + M < 2*a := by
  classical
  let Q := 2^(2*p)
  let k := M + Q + 2
  have bounds (q : Nat) : ∃ S : Nat, 0 < q → ∀ A, S ≤ A → ∀ y : History, Law y →
      (∀ t i, y t (i+q) = y t i) → (∀ t i, y (t+p*q) i = y t i) →
      ¬Match (leftEnd q k) (S : Int) (moving h A) (y A) := by
    by_cases pos : 0 < q
    · obtain ⟨R, age, block⟩ := RungFour.no_cyclic_strip (movingWest law seed)
        q (p*q) k pos (Nat.mul_pos hp pos)
      exact ⟨max R age, fun _ A old y ly sy ty m =>
        block A (by omega) y ly sy ty (fun i lo hi => m i lo (by omega))⟩
    · exact ⟨0, fun hq => (pos hq).elim⟩
  obtain ⟨B, hb⟩ := finite_bound (fun q => (bounds q).choose) Q
  refine ⟨B+Q+1, ?_⟩
  intro a b old east centre
  apply Classical.byContradiction
  intro short
  obtain ⟨q, hq, size, y, ly, sy, ty, agree⟩ := Carpet.periodic_carpet law hp east centre
  have small := hb q size
  apply (bounds q).choose_spec hq a (by omega) y ly sy ty
  intro i lo hi
  apply agree i
  · unfold leftEnd at lo
    dsimp [k] at lo
    change q ≤ Q at size
    omega
  · change i ≤ (a : Int)+1-(Q : Nat)
    omega

/-- The same conclusion holds for the information the centre actually reads.
Writing the masked bit into the eastern neighbour leaves every western update valid. -/
theorem masked_window_margin {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 0 a b p →
      (∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) →
      b + M < 2*a := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i
      simp [g, law t 0 (by decide), Ruliology.CellularAutomata.Rule30Jen.rule]
    · have right : i+1 ≤ 0 := by omega
      have left : i-1 ≤ 0 := by omega
      simpa [g, hi, right, left] using law t i hi
  obtain ⟨N, bound⟩ := window_margin gw (by intro i hi; simpa [g, hi] using seed i hi) p M hp
  exact ⟨N, fun a b old centre aux => bound a b old
    (by simpa [Carpet.Window, g] using aux) (by simpa [Carpet.Window, g] using centre)⟩

end Rung4

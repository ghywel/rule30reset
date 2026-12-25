import Curves

namespace D5Curves
open Ruliology.CellularAutomata Rule30Diagonals Rule30RightPeriods
open Rule30UniversalRadixAutomaticity (IsRadixAutomatic)
open Rule30Problem3Bounds (bitLen lt_two_pow_bitLen two_pow_le_of_lt_bitLen)

private theorem high {g : Nat → Nat} (cap : ∀ l, g l ≤ l) {t E x : Nat}
    (lo : t < 2 ^ E) (pos : 1 ≤ x) (room : 2 * bitLen x + 1 ≤ E) :
    eastCurveAt g (t + 2 ^ E * x) = R (g (E + bitLen x)) t := by
  by_cases big : 2 ≤ g (E + bitLen x)
  · exact eastCurveAt_high cap lo pos room big
  unfold eastCurveAt
  rw [bitLen_add_mul lo pos]
  rcases (show g (E + bitLen x) = 0 ∨ g (E + bitLen x) = 1 by omega) with hz | ho
  · rw [hz, R_zero, R_zero]
  · rw [ho, show E = E - 1 + 1 by omega, Nat.mul_comm (2 ^ (E - 1 + 1))]
    exact ((per_one (E-1)).mul x) t

private theorem first_on (j : Nat) : R j ((j+1)/2) = true := by
  cases j with
  | zero => exact R_zero _
  | succ j => exact R_half (by omega)

private theorem first_same {j k : Nat}
    (agree : ∀ t ≤ max ((j+1)/2) ((k+1)/2), R j t = R k t) :
    (j+1)/2 = (k+1)/2 := by
  have left := first_on j
  have right := first_on k
  rcases Nat.lt_trichotomy ((j+1)/2) ((k+1)/2) with h | h | h
  · have e := agree ((j+1)/2) (Nat.le_max_left _ _)
    rw [left,R_lt (by omega)] at e
    contradiction
  · exact h
  · have e := agree ((k+1)/2) (Nat.le_max_right _ _)
    rw [right,R_lt (by omega)] at e
    contradiction

private theorem beyond_linear (A B : Nat) : ∃ W, ∀ w ≥ W, A*w+B < 2^w := by
  obtain ⟨W, hw, good⟩ := exists_lin_lt A B 1
  refine ⟨W, ?_⟩
  have ha : A ≤ A*W := by
    calc
      A = A*1 := (Nat.mul_one _).symm
      _ ≤ A*W := Nat.mul_le_mul_left _ hw
  have later : ∀ i, A*(W+i)+B < 2^(W+i) := by
    intro i
    induction i with
    | zero => simpa using good
    | succ i ih =>
      rw [Nat.add_succ, Nat.pow_succ, Nat.mul_succ]
      have := Nat.mul_le_mul_left A (show W ≤ W+i by omega)
      omega
  intro w le
  simpa [show W+(w-W)=w by omega] using later (w-W)

/-- Automaticity in any base bounds the depth, even when the depth is allowed to fall. -/
theorem bounded_depth_of_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (automatic : IsRadixAutomatic b hb (eastCurveAt g)) :
    ∃ C, ∀ l, g l ≤ C := by
  obtain ⟨N,P,hP,shift⟩ := pump hb
    ((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases
      b hb (eastCurveAt g)).1.1 automatic)
  let B := bitLen b
  let C := (1+N+2*P)*B+1
  obtain ⟨W,large⟩ := beyond_linear (3*B+1) (3*C+5)
  let first := fun l => (g l+1)/2
  have repeatEarlier (l : Nat) (size : 2^W ≤ l) : ∃ l' < l, first l' = first l := by
    have pos : 1 ≤ l := Nat.le_trans (Nat.one_le_two_pow) size
    let w := bitLen l - 1
    have floor : 2^w ≤ l := two_pow_bitLen_pred pos
    have ceiling : l < 2^(w+1) := by
      rw [show w+1=bitLen l by have := bitLen_pos pos; omega]
      exact lt_two_pow_bitLen l
    have ge : W ≤ w := by
      apply Nat.le_of_not_lt
      intro h
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w+1≤W by omega)) size) ceiling
    let a := w+1
    let x := b^(a+N)
    let y := b^(a+N+2*P)
    have hx : 1 ≤ x := Nat.pow_pos (by omega)
    have hy : 1 ≤ y := Nat.pow_pos (by omega)
    have hxy : 4*x ≤ y := by
      change 4*b^(a+N) ≤ b^(a+N+2*P)
      rw [Nat.pow_add b (a+N) (2*P),Nat.mul_comm 4]
      apply Nat.mul_le_mul_left
      have h1 : 2^2 ≤ 2^(2*P) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2^(2*P) ≤ b^(2*P) := Nat.pow_le_pow_left hb _
      exact Nat.le_trans h1 h2
    have growth : bitLen x + 2 ≤ bitLen y :=
      Nat.le_trans (bitLen_four_mul hx) (bitLen_mono (by omega) hxy)
    have ysmall : bitLen y ≤ w*B+C := by
      have le := bitLen_pow_le (b:=b) (by omega) (a+N+2*P)
      rw [show a+N+2*P=w+(1+N+2*P) by dsimp [a]; omega, Nat.add_mul] at le
      simpa [y,a,B,C,Nat.add_assoc] using le
    have plenty : 3*bitLen y+w+5 ≤ l := by
      have h := Nat.lt_of_lt_of_le (large w ge) floor
      rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc] at h
      have h' := Nat.mul_le_mul_left 3 ysmall
      rw [Nat.mul_add,Nat.mul_left_comm 3 w] at h'
      have e : 3 * B * w = w * (3*B) := Nat.mul_comm _ _
      rw [← Nat.mul_assoc, e] at h
      omega
    let E := l-bitLen y
    have Ey : E+bitLen y=l := by dsimp [E]; omega
    have xsm : E+bitLen x<l := by omega
    let l' := E+bitLen x
    refine ⟨l',xsm,first_same ?_⟩
    intro t ht
    have top : t ≤ l := by
      have h1 := cap l'
      have h2 := cap l
      dsimp [first,l'] at *
      omega
    have ht2 : t<2^(w+1) := Nat.lt_of_le_of_lt top ceiling
    have htE : t<2^E := Nat.lt_of_lt_of_le ht2
      (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega))
    have hta : t<b^a := Nat.lt_of_lt_of_le ht2 (Nat.pow_le_pow_left hb _)
    have left := high cap htE hx (by dsimp [E]; omega)
    have right := high cap htE hy (by dsimp [E]; omega)
    have h := shift a t N 2 (2^E) hta (Nat.le_refl _)
    rw [Nat.mul_comm (b^(a+N+2*P)),Nat.mul_comm (b^(a+N)),right,left,Ey] at h
    exact h.symm
  have bound : ∀ l, first l ≤ 2^W := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      by_cases size : 2^W ≤ l
      · obtain ⟨l',lt,eq⟩ := repeatEarlier l size
        exact eq ▸ ih l' lt
      · have h := cap l
        dsimp [first]
        omega
  refine ⟨2*2^W, fun l => ?_⟩
  have h := bound l
  dsimp [first] at h
  omega

theorem unbounded_depth_not_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (unbounded : ∀ C, ∃ l, C < g l) :
    ¬ IsRadixAutomatic b hb (eastCurveAt g) := by
  intro h
  obtain ⟨C, H⟩ := bounded_depth_of_automatic hb cap h
  obtain ⟨l, lt⟩ := unbounded C
  exact (Nat.not_lt_of_ge (H l)) lt

end D5Curves

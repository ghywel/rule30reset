import RelayShield
import Ruliology.CellularAutomata.Rule30Realization

/-! The two-ring bound on Molina's original `e76` half-line, with its
    `0001` driver and its literal `freeBit` observable. -/
namespace MolinaRelay

open EtherGateShield RelayShield
open Ruliology.CellularAutomata
open Rule30Jen Rule30Ether Rule30EtherDefectTransport

/-- In an intact four-tick block the physical site at offset three reads
    Molina's driver, started one tick after phase zero. -/
private theorem marker {F : Nat → Nat → Bool} (hf : IsR30 F) (h0 : ∀ t, F t 0 = clock t)
    (m : Nat) (w : Wall (F (4*m))) (s : Nat) (hs : s < 4) :
    F (4*m+s) 3 = wordAt w0001 (1+(4*m+s)) := by
  let A := fun u p => F (4*m+u) p
  have step (u p : Nat) : A (u+1) (p+1) = rule (A u p) (A u (p+1)) (A u (p+2)) :=
    hf (4*m+u) p
  change Wall (A 0) at w
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := w
  have zer : A 0 0 = true := by
    change F (4*m+0) 0 = true
    rw [h0,clock_alternates]
    simp only [decide_eq_true_eq]
    omega
  have phase : wordAt w0001 (1+(4*m+s)) = wordAt w0001 (1+s) := by
    unfold wordAt; congr 1; omega
  rw [phase]
  change A s 3 = _
  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl
  · exact h3
  · rw [step 0 2,h2,h3,h4]; decide
  · rw [step 1 2,step 0 1,step 0 2,step 0 3,h1,h2,h3,h4,h5]; decide
  · rw [step 2 2,step 1 1,step 1 2,step 1 3,step 0 0,step 0 1,step 0 2,
        step 0 3,step 0 4,zer,h1,h2,h3,h4,h5,h6]
    decide

/-- Transfer any all-completion alternating-observer bound to the original
    e76 samples. Build the comparison row at original tick one, placing the
    alternating observer three sites west of Molina's driver. -/
theorem freeBit_of_full_line_shield (k B : Nat) (hk : 1 ≤ k) (shield : Shield k (4*B+10))
    (x : Nat → Bool) (ha : AgreeUpTo x (7*k-2)) :
    ∀ m, m ≤ B → freeBit x m = false := by
  let c := wordAt w0001
  let y (j : Int) := if j ≤ 3 then refZ 0 j else drv c x 1 (j-3).toNat
  let G := Rule30Realization.evol y
  have hg : FullRule G := fun _ _ => rfl
  have initial (j : Int) (hj : j ≤ ((7*k : Nat):Int)) : G 0 j = refZ 0 j := by
    change y j = _
    dsimp [y]
    split
    · rfl
    · rename_i hb
      have h := drv_e76_cone x (7*k-2) ha 1 (j-3).toNat (by omega)
      refine h.trans ?_
      apply ether_congr _ rfl
      omega
  let F := driven G
  have hf : IsR30 F := drv_isR30 _ _
  have h0 : ∀ t, F t 0 = clock t := drv_col0 _ _
  have init (p : Nat) (hp : 1 ≤ p) (h6 : p ≤ 6) : F 0 p = ref 0 p :=
    (drv_init _ _ p hp).trans ((initial _ (by omega)).trans (refZ_nat _ _))
  have wall : Wall (F 0) := by
    unfold Wall
    rw [init 1 (by decide) (by decide),init 2 (by decide) (by decide),
        init 3 (by decide) (by decide),init 4 (by decide) (by decide),
        init 5 (by decide) (by decide),init 6 (by decide) (by decide)]
    decide
  have closed (n : Nat) (hn : n < B) : ¬ Opens (F (4*n)) := by
    intro bad
    have ex : ∃ z, z ≤ n ∧ Opens (F (4*z)) := ⟨n,Nat.le_refl _,bad⟩
    obtain ⟨z,⟨hz,ho⟩,least⟩ := Rule30DrivenLeft.exists_least_nat ex
    have hc (i : Nat) (hi : i < z) : ¬ Opens (F (4*i)) :=
      fun o => least i hi ⟨by omega,o⟩
    have different := (first_opening_centre_time hg
      (fun j hj => initial j (by omega)) wall z hc ho).2
    exact different (shield G hg initial _ (by omega) 0 (by decide))
  have walls := wall_blocks hf h0 B wall closed
  have driver (t : Nat) (ht : t ≤ 4*B) : F t 3 = c (1+t) := by
    let m := t/4
    let s := t%4
    have eq : 4*m+s=t := by dsimp [m,s]; omega
    have h := marker hf h0 m (walls m (by dsimp [m]; omega)) s (Nat.mod_lt _ (by decide))
    rw [eq] at h
    exact h
  have same : ∀ t, t ≤ 4*B → ∀ p : Nat, F t (3+p) = drv c x (1+t) p := by
    intro t
    induction t with
    | zero =>
      intro ht p
      cases p with
      | zero => exact (driver 0 ht).trans (drv_col0 _ _ 1).symm
      | succ p =>
        change drv clock _ 0 (3+(p+1)) = _
        rw [drv_init _ _ _ (by omega)]
        change y ((3+(p+1):Nat):Int) = _
        dsimp [y]
        rw [ite_eq_right (by omega)]
        congr 1
        omega
    | succ t ih =>
      intro ht p
      cases p with
      | zero => exact (driver _ ht).trans (drv_col0 _ _ _).symm
      | succ p =>
        change F (t+1) ((3+p)+1) = drv c x ((1+t)+1) (p+1)
        rw [hf]
        simp only [Nat.add_assoc,ih (by omega : t ≤ 4*B),drv]
  intro m hm
  have white := (walls m hm).2.2.2.1
  have e := same (4*m) (by omega) 1
  change F (4*m) 4 = drv c x (1+4*m) 1 at e
  change drv c x (4*m+1) 1 = false
  rw [show 4*m+1 = 1+4*m by omega,← e]; exact white

theorem odd_freeBit (a : Nat) (x : Nat → Bool) (ha : AgreeUpTo x (7*(2*a+1)-2)) :
    ∀ m, m ≤ 19*a+1 → freeBit x m = false := by
  apply freeBit_of_full_line_shield _ _ (by omega : 1 ≤ 2*a+1) _ x ha
  rw [show 4*(19*a+1)+10 = 76*a+14 by omega]
  exact odd_full_line_shield a

theorem even_freeBit (a : Nat) (x : Nat → Bool) (ha : AgreeUpTo x (7*(2*a+2)-2)) :
    ∀ m, m ≤ 19*a+9 → freeBit x m = false := by
  apply freeBit_of_full_line_shield _ _ (by omega : 1 ≤ 2*a+2) _ x ha
  rw [show 4*(19*a+9)+10 = 76*a+46 by omega]
  exact even_full_line_shield a

/-- Direct comparison under Molina's exact initial prefix. Keep the larger
    of his 8q bound and the present one at every depth. -/
theorem original_odd_freeBit (a : Nat) (x : Nat → Bool) (ha : AgreeUpTo x (7*(2*a+1)+3)) :
    ∀ m, m ≤ max (8*(2*a+1)) (19*a+1) → freeBit x m = false := by
  intro m hm
  by_cases h : m ≤ 8*(2*a+1)
  · exact (e76_b3_shielding_8q_plus_1 x _ (by omega) ha).2 m h
  · exact odd_freeBit a x (fun p h1 h2 => ha p h1 (by omega)) m (by omega)

theorem original_even_freeBit (a : Nat) (x : Nat → Bool) (ha : AgreeUpTo x (7*(2*a+2)+3)) :
    ∀ m, m ≤ max (8*(2*a+2)) (19*a+9) → freeBit x m = false := by
  intro m hm
  by_cases h : m ≤ 8*(2*a+2)
  · exact (e76_b3_shielding_8q_plus_1 x _ (by omega) ha).2 m h
  · exact even_freeBit a x (fun p h1 h2 => ha p h1 (by omega)) m (by omega)

end MolinaRelay

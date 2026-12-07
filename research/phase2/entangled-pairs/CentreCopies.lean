import Ruliology.CellularAutomata.Rule30Diagonals
import Ruliology.CellularAutomata.Rule30LeftUnbounded

namespace CentreCopies
open Ruliology.CellularAutomata
open Rule30Jen (cell)
open Rule30Diagonals (R R_periodic)
open Rule30LeftUnbounded (code code_lt code_inj)

private def age (L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => age L n + (n+1)*2^(age L n+L)

private theorem grows (L n : Nat) : age L n < age L (n+1) := by
  have positive := Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos (age L n+L))
  exact Nat.lt_add_of_pos_right positive

private theorem monoAge (L i j : Nat) (ij : i ≤ j) : age L i ≤ age L j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]; exact Nat.le_refl _
    · have := ih (by omega)
      have := grows L j
      omega

private theorem large (L i : Nat) : i ≤ age L i := by
  induction i with
  | zero => omega
  | succ i ih => have := grows L i; omega

private theorem adds (L i j : Nat) (ij : i ≤ j) :
    ∃ k, age L j = age L i + k*2^(age L i+L) := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact ⟨0,by simp⟩
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; exact ⟨0,by simp⟩
    · have le : i ≤ j := by omega
      obtain ⟨k,hk⟩ := ih le
      have ordering := monoAge L i j le
      obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (show age L i+L ≤ age L j+L by omega)
      refine ⟨k+(j+1)*2^d,?_⟩
      have factor : 2^(age L j+L) = 2^d*2^(age L i+L) := by
        rw [ed,Nat.pow_add 2 (age L i+L) d,Nat.mul_comm]
      change age L j+(j+1)*2^(age L j+L) = _
      rw [factor,←Nat.mul_assoc,Nat.add_mul k,←Nat.add_assoc,←hk]

private theorem echo (L i j u : Nat) (ij : i ≤ j) (hu : u<L) :
    cell (age L j+u) ((age L j : Int)-age L i) = cell (age L i+u) 0 := by
  obtain ⟨k,hk⟩ := adds L i j ij
  obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (show age L i+u ≤ age L i+L by omega)
  have eq := Rule30LeftReset.periodic_iter (s := 0)
    (f := R (age L i+u)) (fun t _ => R_periodic (age L i+u) t)
    (k*2^d) (age L i+u) (by omega)
  have jump : (k*2^d)*2^(age L i+u) = k*2^(age L i+L) := by
    rw [ed,Nat.pow_add 2 (age L i+u) d,Nat.mul_comm (2^(age L i+u)),Nat.mul_assoc]
  rw [jump] at eq
  unfold R at eq
  rw [show age L i+u + k*2^(age L i+L) = age L j+u by omega] at eq
  simpa only [show ((age L j+u : Nat)-(age L i+u : Nat):Int) =
    (age L j : Int)-age L i by omega, Int.sub_self] using eq

private theorem cofinal (f : Nat → Nat) (B : Nat) (bound : ∀ i, f i < B) :
    ∃ c, ∀ N, ∃ i, N ≤ i ∧ f i=c := by
  apply Classical.byContradiction
  intro failure
  have stops (c : Nat) : ∃ N, ∀ i, N ≤ i → f i ≠ c := by
    apply Classical.byContradiction
    intro never
    apply failure
    refine ⟨c, fun N => Classical.byContradiction (fun absent => never ⟨N,?_⟩)⟩
    exact fun i hi heq => absent ⟨i,hi,heq⟩
  have boundAll (k : Nat) : ∃ N, ∀ i, N ≤ i → k ≤ f i := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨N,prev⟩ := ih
      obtain ⟨M,last⟩ := stops k
      exact ⟨max N M, fun i hi => by
        have := prev i (by omega)
        have := last i (by omega)
        omega⟩
  obtain ⟨N,ends⟩ := boundAll B
  have := ends N (by omega)
  have := bound N
  omega

/-- For each length a single word recurs on the actual centre and at all
the eastern offsets from earlier selected ages, simultaneously. The chosen
word may itself be constant. -/
theorem centre_many_copies (L : Nat) :
    ∃ word : Nat → Bool, ∃ A : Nat → Nat,
      (∀ i, A i+i < A (i+1)) ∧ ∀ i j, i ≤ j → ∀ u, u < L →
      cell (A j+u) ((A j : Int)-A i) = word u := by
  let w (n t : Nat) := cell (age L n+t) 0
  obtain ⟨c,often⟩ := cofinal (fun n => code (w n) L) (2^L) (fun n => code_lt (w n) L)
  let next (N : Nat) := Classical.choose (often N)
  have spec (N : Nat) : N ≤ next N ∧ code (w (next N)) L = c := Classical.choose_spec (often N)
  let ix : Nat → Nat := Nat.rec (next 0) (fun i prev => next (age L prev+i+1))
  have codes (i : Nat) : code (w (ix i)) L = c := by
    cases i with
    | zero => exact (spec 0).2
    | succ i => exact (spec _).2
  have increases (i : Nat) : age L (ix i)+i < ix (i+1) := by
    have := (spec (age L (ix i)+i+1)).1
    change age L (ix i)+i < next (age L (ix i)+i+1)
    omega
  have ordered (i j : Nat) (le : i ≤ j) : ix i ≤ ix j := by
    induction j with
    | zero =>
      obtain rfl : i=0 := by omega
      exact Nat.le_refl _
    | succ j ih =>
      by_cases endpt : i=j+1
      · rw [endpt]; exact Nat.le_refl _
      · have := ih (by omega)
        have := large L (ix j)
        have := increases j
        omega
  refine ⟨w (ix 0), fun j => age L (ix j), ?_, ?_⟩
  · intro i
    change age L (ix i)+i < age L (ix (i+1))
    have := increases i
    have := large L (ix (i+1))
    omega
  · intro i j le u hu
    exact (echo L (ix i) (ix j) u (ordered _ _ le) hu).trans
      (code_inj (w (ix i)) (w (ix 0)) L ((codes i).trans (codes 0).symm) u hu)

end CentreCopies

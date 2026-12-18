module

public import WheelFirstErase

/-!
If a forced extension stays white, switching one later choice must create a
solid black ray one tick before its exterior turns white. A finite version
works in a triangle. Depth 0 is the site next to the centre.
-/
@[expose] public section
namespace WheelPair128
open Ruliology.CellularAutomata.Rule30ZeroBoundary (lam recon recon_two recon_local recon_shift)
open Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks (initial)

def cell (a : Nat → Bool) (j t : Nat) := recon (tape a) (j+1) t

theorem cell_zero (a : Nat → Bool) (j : Nat) : cell a j 0 = initial (tape a) j :=
  seed_initial _ _

private theorem inv (a : Nat → Bool) (j t : Nat) :
    cell a (j+2) t = xor (cell a (j+1) (t+1)) (cell a (j+1) t || cell a j t) :=
  recon_two _ (j+1) t

/-- The first-choice erasure can be applied at any block boundary in time. -/
theorem at_boundary {a b : Nat → Bool} {k : Nat} (later : ∀ i > k, a i = b i)
    (j : Nat) (hj : 757 ≤ j) : cell a j (128*k) = cell b j (128*k) := by
  have shift (c : Nat → Bool) : cell c j (128*k) = initial (tape (fun i => c (i+k))) j := by
    rw [← cell_zero]
    unfold cell
    rw [← Nat.zero_add (128*k), recon_shift]
    have eq : (fun s => tape c (s+128*k)) = tape (fun i => c (i+k)) := by
      funext s
      unfold tape
      rw [show (s+128*k)/128 = s/128+k by omega,
        show (s+128*k)%128 = s%128 by omega]
    rw [eq]
  rw [shift, shift]
  exact first_erased (fun i hi => later (i+k) (by omega)) j hj

private theorem early {a b : Nat → Bool} {k j t : Nat} (pref : ∀ i < k, a i = b i)
    (h : j+t < 128*k+78) : cell a j t = cell b j t := by
  apply recon_local
  intro i hi
  unfold tape
  by_cases p : (t+i)/128 < k
  · rw [pref _ p]
  · exact common_head _ _ ⟨_,by omega⟩

/-- An upper bound P on the other diagonal. Either P is always true, or P i means i ≤ N. -/
private def Clear (c : Nat → Bool) (P : Nat → Prop) (u t : Nat) :=
  ∀ j, u+t ≤ j → P (j+t) → cell c j t = false

private theorem forward_clear {c : Nat → Bool} {P : Nat → Prop} {u : Nat}
    (down : ∀ i j, i ≤ j → P j → P i) (start : Clear c P u 0) :
    ∀ t, Clear c P u t := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    intro j hj hp
    have h := inv c (j-1) t
    rw [show j-1+1 = j by omega, ih _ (by omega) (down _ _ (by omega) hp),
      ih (j-1) (by omega) (down _ _ (by omega) hp),
      ih j (by omega) (down _ _ (by omega) hp)] at h
    simpa using h.symm

private theorem transition {q : Nat → Prop} {t : Nat} (bad : ¬ q 0) (good : q t) :
    ∃ s < t, ¬ q s ∧ q (s+1) := by
  induction t with
  | zero => exact False.elim (bad good)
  | succ t ih =>
    by_cases h : q t
    · obtain ⟨s,lt,p⟩ := ih h
      exact ⟨s,by omega,p⟩
    · exact ⟨t,by omega,h,good⟩

private theorem bar {c : Nat → Bool} {P : Nat → Prop} {u s : Nat}
    (down : ∀ i j, i ≤ j → P j → P i)
    (bad : ¬ Clear c P u s) (good : Clear c P u (s+1)) :
    ∀ j, u+s+2 ≤ j → P (j+s) → cell c j s = true := by
  let v := u+s
  have eq (i : Nat) (hi : v ≤ i) (p : P (i+2+s)) :
      cell c (i+2) s = (cell c (i+1) s || cell c i s) := by
    rw [inv, good (i+1) (by unfold v at hi; omega) (by rwa [show i+1+(s+1)=i+2+s by omega])]
    simp
  have all (i : Nat) (hi : v ≤ i) (p : P (i+s))
      (a : cell c v s = false) (b : cell c (v+1) s = false) : cell c i s = false := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i = v
      · rwa [h]
      by_cases k : i = v+1
      · rwa [k]
      have r := eq (i-2) (by omega) (by rwa [show i-2+2=i by omega])
      rw [show i-2+2=i by omega, ih (i-2+1) (by omega) (by omega) (down _ _ (by omega) p),
        ih (i-2) (by omega) (by omega) (down _ _ (by omega) p)] at r
      exact r
  intro j hj hp
  change v+2 ≤ j at hj
  induction hj with
  | refl =>
    rw [eq _ (by omega) hp]
    cases a : cell c v s <;> cases b : cell c (v+1) s
    · exact False.elim (bad (fun i hi p => all i hi p a b))
    all_goals rfl
  | @step j hj ih =>
    change v+2 ≤ j at hj
    have r := eq (j-1) (by omega) (by rwa [show j-1+2=j+1 by omega])
    rw [show j-1+2=j+1 by omega, show j-1+1=j by omega, ih (down _ _ (by omega) hp)] at r
    exact r

private theorem collapse {a b : Nat → Bool} {n k : Nat} {P : Nat → Prop}
    (late : n ≤ k) (reach : 757 ≤ 128*n+128*k)
    (pref : ∀ i < k, a i = b i) (flip : a k ≠ b k) (later : ∀ i > k, a i = b i)
    (down : ∀ i j, i ≤ j → P j → P i) (large : P (128*n+256*k+2))
    (white : ∀ j ≥ 128*n, P j → initial (tape a) j = false) :
    ∃ s < 128*k, 128*k+78 ≤ 128*n+2*s ∧
      (∀ j, 128*n+s+2 ≤ j → P (j+s) → cell b j s = true) ∧
      Clear b P (128*n) (s+1) := by
  have hw := forward_clear (u := 128*n) (c := a) down (by
    intro j hj hp
    rw [cell_zero]
    exact white j hj hp)
  have last : Clear b P (128*n) (128*k) := by
    intro j hj hp
    rw [← at_boundary later j (by omega)]
    exact hw _ j hj hp
  have first : ¬ Clear b P (128*n) 0 := by
    intro h
    have h1 := h (128*k+78) (by omega) (down _ _ (by omega) large)
    rw [cell_zero] at h1
    exact flip ((probe_iff pref).mp ((white _ (by omega) (down _ _ (by omega) large)).trans h1.symm))
  obtain ⟨s,lt,no,yes⟩ := transition first last
  have solid := bar down no yes
  refine ⟨s,lt,?_,solid,yes⟩
  apply Nat.le_of_not_gt
  intro h
  have hp := down (128*n+s+2+s) _ (by omega) large
  have pair (j : Nat) (lo : 128*n+s ≤ j) (hi : j ≤ 128*n+s+1) :
      cell b j s = false := by
    rw [← early (j:=j) (t:=s) pref (by omega)]
    exact hw s j lo (down _ _ (by omega) hp)
  have he := inv b (128*n+s) s
  rw [solid _ (by omega) hp, yes _ (by omega) (down _ _ (by omega) hp),
    pair _ (by omega) (by omega), pair _ (by omega) (by omega)] at he
  contradiction

/-- A finite white interval would force a solid black band in the switched order.
The band extends to the upper diagonal N. -/
theorem finite_collapse {a b : Nat → Bool} {n k N : Nat}
    (late : n ≤ k) (reach : 757 ≤ 128*n+128*k)
    (pref : ∀ i < k, a i = b i) (flip : a k ≠ b k) (later : ∀ i > k, a i = b i)
    (large : 128*n+256*k+2 ≤ N)
    (white : ∀ j ≥ 128*n, j ≤ N → initial (tape a) j = false) :
    ∃ s < 128*k, 128*k+78 ≤ 128*n+2*s ∧
      (∀ j, 128*n+s+2 ≤ j → j+s ≤ N → cell b j s = true) ∧
      ∀ j, 128*n+s+1 ≤ j → j+s+1 ≤ N → cell b j (s+1) = false := by
  obtain ⟨s,h,g,q,e⟩ := collapse (P:=fun j => j ≤ N) late reach pref flip later
    (fun _ _ i j => Nat.le_trans i j) large white
  exact ⟨s,h,g,q,fun j hj hN => e j (by omega) (by change j+(s+1) ≤ N; omega)⟩

/-- One white anywhere in each listed band certifies a nonprobe black. -/
theorem other_of_whites {a b : Nat → Bool} {n k N : Nat}
    (forced : Forced a n) (late : n ≤ k) (reach : 757 ≤ 128*n+128*k)
    (pref : ∀ i < k, a i = b i) (flip : a k ≠ b k) (later : ∀ i > k, a i = b i)
    (large : 128*n+256*k+2 ≤ N)
    (holes : ∀ s < 128*k, 128*k+78 ≤ 128*n+2*s →
      ∃ j, 128*n+s+2 ≤ j ∧ j+s ≤ N ∧ cell b j s = false) : Other a n (N+1) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,lt,lo,solid,_⟩ := finite_collapse late reach pref flip later large (by
    intro j hj hj'
    cases h : initial (tape a) j with
    | false => rfl
    | true => exact False.elim (no (other_of_black forced hj (by omega) h)))
  obtain ⟨j,hj,hj',e⟩ := holes s lt lo
  rw [solid j hj hj'] at e
  contradiction

/-- Failure at n would force the opposite order at EVERY sufficiently late k
to have a whole black half-line which turns white at the following tick. -/
theorem ray_collapse {a b : Nat → Bool} {n k : Nat}
    (late : n ≤ k) (reach : 757 ≤ 128*n+128*k)
    (pref : ∀ i < k, a i = b i) (flip : a k ≠ b k) (later : ∀ i > k, a i = b i)
    (white : ∀ j ≥ 128*n, initial (tape a) j = false) :
    ∃ s < 128*k, 128*k+78 ≤ 128*n+2*s ∧
      (∀ j ≥ 128*n+s+2, cell b j s = true) ∧
      ∀ j ≥ 128*n+s+1, cell b j (s+1) = false := by
  obtain ⟨s,h,g,q,e⟩ := collapse (P:=fun _ => True) late reach pref flip later
    (by simp) trivial (fun j hj _ => white j hj)
  exact ⟨s,h,g,fun j hj => q j hj trivial,fun j hj => e j (by omega) trivial⟩

end WheelPair128

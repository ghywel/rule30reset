import Ruliology.CellularAutomata.Rule30Prize

/-! Seven unweighted counts, all measured on windows straddling zero, recover
the seven individual triangle indicators. No triangle locations are recorded. -/
namespace TriangleWindowCounts

def count (v : Fin 7 → Nat) (w : Fin 7) : Nat :=
  match w.val with
  | 0 => v 0 + v 1 + v 2 + v 3
  | 1 => v 1 + v 2 + v 3
  | 2 => v 2 + v 3
  | 3 => v 3 + v 4
  | 4 => v 3 + v 4 + v 5
  | 5 => v 3 + v 4 + v 5 + v 6
  | _ => v 2 + v 3 + v 4

theorem recover {v z : Fin 7 → Nat} (h : ∀ w, count v w = count z w) (i : Fin 7) :
    v i = z i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  change v 0 + v 1 + v 2 + v 3 = z 0 + z 1 + z 2 + z 3 at h0
  change v 1 + v 2 + v 3 = z 1 + z 2 + z 3 at h1
  change v 2 + v 3 = z 2 + z 3 at h2
  change v 3 + v 4 = z 3 + z 4 at h3
  change v 3 + v 4 + v 5 = z 3 + z 4 + z 5 at h4
  change v 3 + v 4 + v 5 + v 6 = z 3 + z 4 + z 5 + z 6 at h5
  change v 2 + v 3 + v 4 = z 2 + z 3 + z 4 at h6
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
    have := i.isLt; omega
  rcases casesI with h|h|h|h|h|h|h <;> subst i <;> omega

def PeriodicTail (f : Nat → Nat) := ∃ a p : Nat, 0 < p ∧ ∀ t ≥ a, f (t+p) = f t

private theorem multiple {f : Nat → Nat} {a p : Nat} (period : ∀ t ≥ a, f (t+p)=f t)
    (t n : Nat) (ht : a ≤ t) : f (t+p*n)=f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]

private theorem common {α : Type} (f : α → Nat → Nat) (xs : List α)
    (each : ∀ i ∈ xs, PeriodicTail (f i)) :
    ∃ a p : Nat, 0<p ∧ ∀ i ∈ xs, ∀ t ≥ a, f i (t+p)=f i t := by
  induction xs with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons i xs ih =>
    obtain ⟨b,q,pq,hq⟩ := each i (by simp)
    obtain ⟨a,p,pp,hp⟩ := ih (fun j hj => each j (by simp [hj]))
    refine ⟨max a b,p*q,Nat.mul_pos pp pq,?_⟩
    intro j mem t ht
    rcases List.mem_cons.mp mem with rfl|hj
    · rw [Nat.mul_comm p q]; exact multiple hq t p (by omega)
    · exact multiple (hp j hj) t q (by omega)

/-- If no common tail period covers the seven cell records, one fixed observing
window has a non-eventually-periodic series of counts without recording positions. -/
theorem irregular_count (v : Nat → Fin 7 → Nat)
    (aper : ∀ a p : Nat, 0<p → (∀ t ≥ a, ∀ i, v (t+p) i=v t i) → False) :
    ∃ w : Fin 7, ¬PeriodicTail (fun t => count (v t) w) := by
  classical
  apply Classical.byContradiction
  intro no
  have each (i : Fin 7) : PeriodicTail (fun t => count (v t) i) := by
    apply Classical.byContradiction
    exact fun e => no ⟨i,e⟩
  obtain ⟨a,p,hp,h⟩ := common (fun w t => count (v t) w) (List.finRange 7)
    (fun i _ => each i)
  exact aper a p hp (fun t ht => recover (fun w => h w (by simp) t ht))

def ticks (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ticks f t n + f (t+n)

private theorem slide (f : Nat → Nat) (t n : Nat) :
    ticks f t n + f (t+n) = f t + ticks f (t+1) n := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    simp only [ticks,show t+1+n=t+(n+1) by omega]
    omega

/-- For every width in time, two windows shifted by one tick have
different spacetime totals arbitrarily late in the same spatial window. -/
theorem changing_totals {f : Nat → Nat} (aper : ¬PeriodicTail f) (T p : Nat) (hp : 0<p) :
    ∃ t ≥ T, ticks f t p ≠ ticks f (t+1) p := by
  classical
  apply Classical.byContradiction
  intro no
  apply aper
  refine ⟨T,p,hp,?_⟩
  intro t ht
  have eq : ticks f t p = ticks f (t+1) p := by
    apply Classical.byContradiction
    exact fun e => no ⟨t,ht,e⟩
  have := slide f t p
  omega

/-- In an aperiodic natural-valued sequence, every positive block length has
    unequal totals on two adjacent, non-overlapping blocks arbitrarily late. -/
theorem disjoint_changing_totals {f : Nat → Nat} (aper : ¬PeriodicTail f) (T p : Nat) (hp : 0<p) :
    ∃ t ≥ T, ticks f t p ≠ ticks f (t+p) p := by
  classical
  apply Classical.byContradiction
  intro no
  let S (t : Nat) := ticks f t p
  have periodic (t : Nat) (ht : T≤t) : S (t+p)=S t := by
    apply Classical.byContradiction
    exact fun e => no ⟨t,ht,fun h=>e h.symm⟩
  -- A decrease in the sliding total would subtract at least one from f on
  -- every successive visit to this residue. Natural-valued readings forbid it.
  have nondec (s : Nat) (hs : T≤s) : S s ≤ S (s+1) := by
    apply Classical.byContradiction
    intro drop
    let F (k : Nat) := f (s+p*k)
    have drift (k : Nat) : S s + F (k+1) = F k + S (s+1) := by
      have e := slide f (s+p*k) p
      change S (s+p*k) + f (s+p*k+p) = f (s+p*k) + S (s+p*k+1) at e
      rw [multiple periodic s k hs, show s+p*k+1=s+1+p*k by omega,
        multiple periodic (s+1) k (by omega)] at e
      simpa only [F,Nat.mul_succ,←Nat.add_assoc] using e
    have bound (k : Nat) : F k + k ≤ F 0 := by
      induction k with
      | zero => simp
      | succ k ih => have := drift k; omega
    have := bound (F 0+1)
    omega
  apply aper
  refine ⟨T,p,hp,?_⟩
  intro t ht
  have monotone (k : Nat) : S (t+1)≤S (t+1+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact Nat.le_trans ih (nondec (t+1+k) (by omega))
  have back := monotone (p-1)
  rw [show t+1+(p-1)=t+p by omega,periodic t ht] at back
  have forward := nondec t ht
  have e := slide f t p
  change S t + f (t+p) = f t + S (t+1) at e
  omega

end TriangleWindowCounts

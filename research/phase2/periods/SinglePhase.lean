module

public import Small
public import SparseSpan
import all Ruliology.CellularAutomata.Rule30FivePairRelay

/-!
# Two changing phases split a period into two bounded intervals

A change at a prescribed period lag is a local endpoint for the sparse
bound. Cut the clock at two such endpoints. They need not occur during
the same turn. With sufficiently few white dates there is room for only
one changing phase, and hence all prescribed lags force deep reversals.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SinglePhase
open Rule30Jen Rule30Realization Rule30SparseSpan Rule30FivePairRelay Rule30SmallReversals

/-- The two arcs cannot both satisfy the local span bound. -/
def NoSplit (k p : Nat) : Prop :=
  ∀ i j : Nat, 0 < i → 0 < j → i+j=k → limit i + limit j < p

private theorem eqPhase {f : Nat → Bool} {T p a b : Nat}
    (per : ∀ t ≥ T, f (t+p) = f t) (ha : T ≤ a) (hb : T ≤ b)
    (e : (a-T)%p = (b-T)%p) : f a = f b := by
  have move (t : Nat) (ht : T ≤ t) (k : Nat) : f (t+p*k) = f t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  have h1 := Nat.mod_add_div (a-T) p
  have h2 := Nat.mod_add_div (b-T) p
  exact (move a ha ((b-T)/p)).symm.trans (by
    rw [show a+p*((b-T)/p) = b+p*((a-T)/p) by omega, move b hb])

private theorem countPhase {f : Nat → Bool} {T p a b : Nat}
    (per : ∀ t ≥ T, f (t+p) = f t) (ha : T ≤ a) (hb : T ≤ b)
    (e : (a-T)%p = (b-T)%p) (n : Nat) : count f a n = count f b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [count, count, eqPhase per ha hb e,
      ih (a:=a+1) (b:=b+1) (by omega) (by omega) (by
        rw [show a+1-T=a-T+1 by omega,show b+1-T=b-T+1 by omega,
          Nat.add_mod, Nat.add_mod (b-T),e])]

/-- Change at a white phase, at lag exactly p. -/
def Change (T p v : Nat) : Prop :=
  T+p ≤ v ∧ cell v 0 = false ∧ cell (v+p) 1 ≠ cell v 1

-- Transfer the span inequality to a cyclic arc with the same endpoint.
private theorem arc {T p v s n : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (c : Change T p v) (hs : T ≤ s) (hn : n ≤ p)
    (phase : (s+n-T)%p = (v+1-T)%p) :
    n ≤ limit (count (fun t => cell t 0) s n) := by
  obtain ⟨late, white, diff⟩ := c
  have z := segmentLimit (x:=seed) (m:=0) (v:=v) (P:=p) (T:=T)
    (by simpa only [evol_seed] using per)
    (by simpa only [evol_seed] using white)
    (by simpa only [evol_seed, Int.zero_add] using diff)
    n (v+1-n) (by omega) (by omega)
  simp only [evol_seed] at z
  have e : (s-T)%p = (v+1-n-T)%p := by
    have h : (s+n-T+(p-n))%p = (v+1-T+(p-n))%p := by
      rw [Nat.add_mod, Nat.add_mod (v+1-T), phase]
    rwa [show s+n-T+(p-n)=s-T+p by omega, show v+1-T+(p-n)=v+1-n-T+p by omega,
      Nat.add_mod_right, Nat.add_mod_right] at h
  rw [countPhase (f:=fun t => cell t 0) per hs (by omega) e]
  exact z

private theorem same {T p u v : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (no : NoSplit (count (fun t => cell t 0) T p) p)
    (a : Change T p u) (b : Change T p v) (lt : (u-T)%p < (v-T)%p) : False := by
  let r := (u-T)%p
  let s := (v-T)%p
  change r < s at lt
  have hs : s < p := Nat.mod_lt _ pos
  let A := T+r+1
  let i := s-r
  let j := p-i
  have hi : 0 < i := by unfold i; omega
  have ij : i+j=p := by unfold i j; omega
  have hj : 0 < j := by unfold j i; omega
  have hu := a.1
  have hv := b.1
  have m := arc (s:=A) (n:=i) per b (by unfold A; omega) (by omega) (by
    rw [show A+i-T=s+1 by unfold A i; omega,show v+1-T=v-T+1 by omega,
      Nat.add_mod (v-T), Nat.add_mod s, Nat.mod_eq_of_lt hs])
  have n := arc (s:=A+i) (n:=j) per a (by unfold A; omega) (by omega) (by
    rw [show A+i+j-T=r+1+p by unfold A; omega, Nat.add_mod_right,
      show u+1-T=u-T+1 by omega, Nat.add_mod (u-T), Nat.add_mod r,
      Nat.mod_eq_of_lt (show r < p by omega)])
  let f := fun t => cell t 0
  have h := splitCount f A i j
  rw [ij, countMove (f:=f) per A (by unfold A; omega)] at h
  have l := no (count f A i) (count f (A+i) j)
  change i ≤ limit (count f A i) at m
  change j ≤ limit (count f (A+i) j) at n
  have mi : 0 < count f A i := by
    apply Classical.byContradiction
    intro e
    rw [show count f A i = 0 by omega] at m
    exact (Nat.not_lt_of_ge m) hi
  have nj : 0 < count f (A+i) j := by
    apply Classical.byContradiction
    intro e
    rw [show count f (A+i) j = 0 by omega] at n
    exact (Nat.not_lt_of_ge n) hj
  exact Nat.not_lt_of_ge (ij ▸ Nat.add_le_add m n : p ≤ _) (l mi nj h.symm)

/-- At most one phase can change. Others settle from T+p at the latest. -/
theorem single {T p : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (no : NoSplit (count (fun t => cell t 0) T p) p) :
    ∃ r < p, OneFree T (T+p) p r := by
  have only : ∃ r < p, ∀ v, Change T p v → (v-T)%p = r := by
    by_cases h : ∃ u, Change T p u
    · obtain ⟨u,a⟩ := h
      refine ⟨(u-T)%p,Nat.mod_lt _ pos,fun v b => ?_⟩
      rcases Nat.lt_trichotomy ((v-T)%p) ((u-T)%p) with lt|e|gt
      · exact False.elim (same pos per no b a lt)
      · exact e
      · exact False.elim (same pos per no a b gt)
    · exact ⟨0,pos,fun v b => False.elim (h ⟨v,b⟩)⟩
  obtain ⟨r,hr,one⟩ := only
  have step (t : Nat) (late : T+p ≤ t) (other : (t-T)%p ≠ r) :
      cell (t+p) (-1) = cell t (-1) := by
    change cell (t+p) (0-1) = cell t (0-1)
    rw [cell_left, cell_left,show t+p+1=t+1+p by omega,
      per (t+1) (by omega), per t (by omega)]
    cases y : cell t 0 with
    | true => simp
    | false =>
      have eq : cell (t+p) 1 = cell t 1 :=
        Classical.byContradiction fun d => other (one t ⟨late,y,d⟩)
      simp [eq]
  let f := fun t => if (t-T)%p = r then false else cell t (-1)
  have periodic (t : Nat) (late : T+p ≤ t) : f (t+p) = f t := by
    unfold f
    rw [show t+p-T=t-T+p by omega, Nat.add_mod_right]
    split
    · rfl
    · exact step t late (by assumption)
  refine ⟨r,hr,?_⟩
  intro t u ht hu e other
  have m : (t-(T+p))%p = (u-(T+p))%p := by
    rwa [show t-T=t-(T+p)+p by omega, show u-T=u-(T+p)+p by omega,
      Nat.add_mod_right,Nat.add_mod_right] at e
  have q := eqPhase periodic ht hu m
  simpa [f, ← e, other] using q

/-- The diagonal must reverse through depth 2p at every prescribed clock lag. -/
theorem forced {T p : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (no : NoSplit (count (fun t => cell t 0) T p) p) :
    ∃ r < p, ∀ S ≥ T+p, ∀ h > 0, p ∣ h → Reversal T p r S h := by
  have cl : Clock T p := fun _ _ a b e => eqPhase (f:=fun t => cell t 0) per a b e
  obtain ⟨r,hr,one⟩ := single pos per no
  exact ⟨r,hr,fun _ a _ b c => prescribed pos cl one (by omega) a b c⟩

private theorem later (i : Nat) (h : 4 ≤ i) :
    limit (i+1) = limit i + (13*(limit i/4+1)+10)/2 := by
  rw [limit]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  rfl

private theorem convex (i : Nat) :
    limit (i+1) + limit (i+1) ≤ limit i + limit (i+2) := by
  by_cases h : i < 4
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide
  rw [later (i+1) (by omega), later i (by omega)]
  omega

private theorem inc (i j : Nat) (h : i ≤ j) :
    limit (i+1) + limit j ≤ limit i + limit (j+1) := by
  induction h with
  | refl => omega
  | step e ih =>
    rename_i n
    change limit (i+1) + limit (n+1) ≤ limit i + limit (n+2)
    have := convex n
    omega

private theorem arcs (a b : Nat) :
    limit (a+1) + limit (b+1) ≤ 9 + limit (a+b+1) := by
  induction b with
  | zero => rw [show limit 1 = 9 by rfl, Nat.add_zero, Nat.add_comm]; exact Nat.le_refl _
  | succ b ih =>
    change limit (a+1) + limit (b+1+1) ≤ 9 + limit (a+b+1+1)
    have := inc (b+1) (a+b+1) (by omega)
    omega

/-- A uniform threshold, including arbitrarily many white dates. -/
theorem threshold {k p : Nat} (h : 9 + limit (k-1) < p) : NoSplit k p := by
  intro i j x y z
  cases i with
  | zero => omega
  | succ a =>
    cases j with
    | zero => omega
    | succ b =>
      rw [show k-1=a+b+1 by omega] at h
      exact Nat.lt_of_le_of_lt (arcs a b) h

/-- Explicit bands for the first five values. -/
theorem bands {k p : Nat}
    (b : k = 1 ∨ (k = 2 ∧ 18 < p) ∨ (k = 3 ∧ 32 < p) ∨
      (k = 4 ∧ 57 < p) ∨ (k = 5 ∧ 91 < p)) : NoSplit k p := by
  rcases b with rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · intro i j x y z; omega
  · exact threshold h
  · exact threshold h
  · exact threshold h
  · exact threshold h

end Ruliology.CellularAutomata.Rule30SinglePhase

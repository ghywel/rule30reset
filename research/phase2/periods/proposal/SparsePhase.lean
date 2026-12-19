module

public import SparseSpan
import all Ruliology.CellularAutomata.Rule30FivePairRelay

/-!
# Two changing phases split a period into two bounded intervals

A change at a prescribed period lag is a local endpoint for the sparse
bound. Cut the clock at two such endpoints. They need not occur during
the same turn. With sufficiently few white dates there is room for only
one changing phase. With a leftmost initial black cell, the exceptional
phase supplies every period-lag disagreement on a white tick and is
active arbitrarily late. The given period must also be least.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparsePhase
open Rule30Jen Rule30Realization Rule30SparseSpan Rule30FivePairRelay Rule30FiniteConfigs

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
def Change (x : Int → Bool) (m : Int) (T p v : Nat) : Prop :=
  T+p ≤ v ∧ evol x v m = false ∧ evol x (v+p) (m+1) ≠ evol x v (m+1)

-- Transfer the span inequality to a cyclic arc with the same endpoint.
private theorem arc {x : Int → Bool} {m : Int} {T p v s n : Nat} (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (c : Change x m T p v) (hs : T ≤ s) (hn : n ≤ p)
    (phase : (s+n-T)%p = (v+1-T)%p) :
    n ≤ limit (count (fun t => evol x t m) s n) := by
  obtain ⟨late, white, diff⟩ := c
  have z := segmentLimit per white diff n (v+1-n) (by omega) (by omega)
  have e : (s-T)%p = (v+1-n-T)%p := by
    have h : (s+n-T+(p-n))%p = (v+1-T+(p-n))%p := by
      rw [Nat.add_mod, Nat.add_mod (v+1-T), phase]
    rwa [show s+n-T+(p-n)=s-T+p by omega, show v+1-T+(p-n)=v+1-n-T+p by omega,
      Nat.add_mod_right, Nat.add_mod_right] at h
  rw [countPhase (f:=fun t => evol x t m) per hs (by omega) e]
  exact z

private theorem same {x : Int → Bool} {m : Int} {T p u v : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p)
    (a : Change x m T p u) (b : Change x m T p v) (lt : (u-T)%p < (v-T)%p) : False := by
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
  have lenI := arc (s:=A) (n:=i) per b (by unfold A; omega) (by omega) (by
    rw [show A+i-T=s+1 by unfold A i; omega,show v+1-T=v-T+1 by omega,
      Nat.add_mod (v-T), Nat.add_mod s, Nat.mod_eq_of_lt hs])
  have n := arc (s:=A+i) (n:=j) per a (by unfold A; omega) (by omega) (by
    rw [show A+i+j-T=r+1+p by unfold A; omega, Nat.add_mod_right,
      show u+1-T=u-T+1 by omega, Nat.add_mod (u-T), Nat.add_mod r,
      Nat.mod_eq_of_lt (show r < p by omega)])
  let f := fun t => evol x t m
  have h := splitCount f A i j
  rw [ij, countMove (f:=f) per A (by unfold A; omega)] at h
  have l := no (count f A i) (count f (A+i) j)
  change i ≤ limit (count f A i) at lenI
  change j ≤ limit (count f (A+i) j) at n
  have mi : 0 < count f A i := by
    apply Classical.byContradiction
    intro e
    rw [show count f A i = 0 by omega] at lenI
    exact (Nat.not_lt_of_ge lenI) hi
  have nj : 0 < count f (A+i) j := by
    apply Classical.byContradiction
    intro e
    rw [show count f (A+i) j = 0 by omega] at n
    exact (Nat.not_lt_of_ge n) hj
  exact Nat.not_lt_of_ge (ij ▸ Nat.add_le_add lenI n : p ≤ _) (l mi nj h.symm)

/-- At all phases except r, the western neighbour is constant on that phase. -/
def FixedExcept (x : Int → Bool) (m : Int) (T p r : Nat) : Prop :=
  ∀ t u, T+p ≤ t → T+p ≤ u → (t-T)%p = (u-T)%p → (t-T)%p ≠ r →
    evol x t (m-1) = evol x u (m-1)

/-- At most one phase can change. Others settle from T+p at the latest. -/
theorem single {x : Int → Bool} {m : Int} {T p : Nat} (pos : 0 < p)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, FixedExcept x m T p r := by
  have only : ∃ r < p, ∀ v, Change x m T p v → (v-T)%p = r := by
    by_cases h : ∃ u, Change x m T p u
    · obtain ⟨u,a⟩ := h
      refine ⟨(u-T)%p,Nat.mod_lt _ pos,fun v b => ?_⟩
      rcases Nat.lt_trichotomy ((v-T)%p) ((u-T)%p) with lt|e|gt
      · exact False.elim (same pos per no b a lt)
      · exact e
      · exact False.elim (same pos per no a b gt)
    · exact ⟨0,pos,fun v b => False.elim (h ⟨v,b⟩)⟩
  obtain ⟨r,hr,one⟩ := only
  have step (t : Nat) (late : T+p ≤ t) (other : (t-T)%p ≠ r) :
      evol x (t+p) (m-1) = evol x t (m-1) := by
    rw [evol_left, evol_left x t,show t+p+1=t+1+p by omega,
      per (t+1) (by omega), per t (by omega)]
    cases y : evol x t m with
    | true => simp
    | false =>
      have eq : evol x (t+p) (m+1) = evol x t (m+1) :=
        Classical.byContradiction fun d => other (one t ⟨late,y,d⟩)
      rw [eq]
  let f := fun t => if (t-T)%p = r then false else evol x t (m-1)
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


/-- Two eventual periods p and q<p give two periods q and p−q.
The onsets may differ. No divisibility assumption on q is needed. -/
theorem least {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p)
    {U q : Nat} (pos : 0 < q) (other : ∀ t ≥ U, evol x (t+q) m = evol x t m) :
    p ≤ q := by
  apply Nat.le_of_not_gt
  intro lt
  let s := T + U
  let f := fun t => evol x t m
  have a := periodLimit m left below s q pos (fun t ht => other t (by unfold s at ht; omega))
  have b := periodLimit m left below (s+q) (p-q) (by omega) (by
    intro t ht
    rw [← other (t+(p-q)) (by unfold s at ht; omega),
      show t+(p-q)+q=t+p by omega, per t (by unfold s at ht; omega)])
  change q ≤ limit (count f s q) at a
  change p-q ≤ limit (count f (s+q) (p-q)) at b
  have i : 0 < count f s q := by
    apply Classical.byContradiction
    intro n
    rw [show count f s q = 0 by omega, limit] at a
    omega
  have j : 0 < count f (s+q) (p-q) := by
    apply Classical.byContradiction
    intro n
    rw [show count f (s+q) (p-q) = 0 by omega, limit] at b
    omega
  have h := splitCount f s q (p-q)
  rw [show q+(p-q)=p by omega, countMove (f:=f) per _ (by unfold s; omega)] at h
  have bad := no _ _ i j h.symm
  omega

/-- A white discrepancy at a positive period lag forces a western change. -/
private theorem both {x : Int → Bool} {m : Int} {T p v h : Nat}
    (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (late : T ≤ v) (mult : p ∣ h) (white : evol x v m = false)
    (diff : evol x (v+h) (m+1) ≠ evol x v (m+1)) :
    evol x (v+h) (m-1) ≠ evol x v (m-1) := by
  have cl (t : Nat) (ht : T ≤ t) : evol x (t+h) m = evol x t m := by
    obtain ⟨k,rfl⟩ := mult
    exact eqPhase (f:=fun z => evol x z m) per (by omega) ht (by
      rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left])
  rw [evol_left, evol_left x v, show v+h+1=v+1+h by omega, cl _ (by omega),
    cl v late, white, Bool.false_or, Bool.false_or]
  cases evol x (v+1) m <;> simp [diff]

/-- At every period lag, all changes observed on white dates are at phase r.
At least one such change occurs in every indicated window. -/
def Active (x : Int → Bool) (lo m : Int) (T p r : Nat) : Prop :=
  FixedExcept x m T p r ∧ ∀ h > 0, p ∣ h →
    (∀ v ≥ T+p, evol x v m = false → evol x (v+h) (m+1) ≠ evol x v (m+1) →
      (v-T)%p = r) ∧
    (∀ S ≥ T+p, ∀ d : Nat, m - (d : Int) = lo - ((S+h : Nat) : Int) →
      ∃ v, S ≤ v ∧ v < S+d ∧ (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1))

/-- One phase works simultaneously for all multiples, on the original clock. -/
theorem active {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (pos : 0 < p) (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, Active x lo m T p r := by
  obtain ⟨r,hr,fix⟩ := single pos per no
  refine ⟨r,hr,fix,?_⟩
  intro h hp mult
  have ph (t : Nat) (ht : T ≤ t) : (t+h-T)%p = (t-T)%p := by
    obtain ⟨k,rfl⟩ := mult
    rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left]
  have cl (t : Nat) (ht : T ≤ t) : evol x (t+h) m = evol x t m :=
    eqPhase (f:=fun z => evol x z m) per (by omega) ht (ph t ht)
  have only (v : Nat) (late : T+p ≤ v) (white : evol x v m = false)
      (diff : evol x (v+h) (m+1) ≠ evol x v (m+1)) : (v-T)%p = r := by
    apply Classical.byContradiction
    intro ne
    exact both per (by omega) mult white diff
      (fix v (v+h) late (by omega) (ph v (by omega)).symm ne).symm
  refine ⟨only,?_⟩
  intro S late d geom
  obtain ⟨s,start,finish,w,disc⟩ :=
    Rule30FiniteMaskedJen.periodic_window left below hp cl (S+h) d (by omega) geom
  have e : s-h+h=s := by omega
  have white : evol x (s-h) m = false := by
    rw [← cl (s-h) (by omega), e, w]
  have diff : evol x (s-h+h) (m+1) ≠ evol x (s-h) (m+1) := by rwa [e]
  exact ⟨s-h,by omega,by omega,only _ (by omega) white diff,white,diff,
    both per (by omega) mult white diff⟩

/-- The common phase is unique. Its two neighbours change together
arbitrarily late at each requested lag, even for a site west of lo. -/
theorem uniquePhase {x : Int → Bool} {lo m : Int} {T p : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (pos : 0 < p) (per : ∀ t ≥ T, evol x (t+p) m = evol x t m)
    (no : NoSplit (count (fun t => evol x t m) T p) p) :
    ∃ r < p, Active x lo m T p r ∧
      (∀ b, Active x lo m T p b → b = r) ∧
      ∀ h > 0, p ∣ h → ∀ S, ∃ v ≥ S, (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1) := by
  obtain ⟨r,hr,a⟩ := active left below pos per no
  have later (h : Nat) (hp : 0 < h) (mult : p ∣ h) (S : Nat) :
      ∃ v ≥ S, (v-T)%p = r ∧ evol x v m = false ∧
        evol x (v+h) (m+1) ≠ evol x v (m+1) ∧ evol x (v+h) (m-1) ≠ evol x v (m-1) := by
    let n := S + T + p + (lo-m).toNat
    let d := ((n : Int) + h + m - lo).toNat
    obtain ⟨v,hv,_,c⟩ := (a.2 h hp mult).2 n (by unfold n; omega)
      d (by unfold d n; omega)
    exact ⟨v,by unfold n at hv; omega,c⟩
  refine ⟨r,hr,a,?_,later⟩
  intro b y
  obtain ⟨v,hv,e,w,ne,_⟩ := later p pos (Nat.dvd_refl p) (T+p)
  exact ((y.2 p pos (Nat.dvd_refl p)).1 v hv w ne).symm.trans e

end Ruliology.CellularAutomata.Rule30SparsePhase

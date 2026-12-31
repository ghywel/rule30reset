module

public import Ruliology.CellularAutomata.Rule30CheckerboardPerturbationCones

/-! Backward lock entry, one weight at a time, is equivalent to forward
growth of the number of mismatches in a bounded window at the front.
There is no assumption on the right tail in the forward statement. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Bridge

open Rule30Realization Rule30CheckerboardLock Rule30CheckerboardPerturbationCones
abbrev Row := Int → Bool

/-- By an even translation put the first mismatch at 0 or 1. -/
def Front (y : Row) : Prop :=
  (∀ i, i < 0 → y i = cb i) ∧ (y 0 ≠ cb 0 ∨ y 1 ≠ cb 1)

def wt (y : Row) : Nat → Nat
  | 0 => 0
  | n+1 => wt y n + if y n = cb n then 0 else 1

def Hit (y : Row) (t : Nat) : Prop := ∃ z L, evol z t = y ∧ Lock z L

def SparseLocks (k : Nat) : Prop :=
  ∀ (y : Row) (w : Nat), Front y → (∀ i, (w:Int) ≤ i → y i = cb i) →
    wt y w ≤ k → ∃ t, Hit y t

def LocalGrowth (k : Nat) : Prop :=
  ∃ T W : Nat, 2 ≤ W ∧ ∀ x : Row, (∀ L, ¬ Lock x L) →
    ∀ t : Nat, T ≤ t → Front (evol x t) → k < wt (evol x t) W

private theorem mono (y : Row) {a b : Nat} (h : a ≤ b) : wt y a ≤ wt y b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem constant (y : Row) {a b : Nat} (g : wt y b ≤ wt y a)
    (i : Int) (l : (a:Int) ≤ i) (r : i < b) : y i = cb i := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i = (j:Int) := ⟨i.toNat,by omega⟩
  have := mono y (show a ≤ j by omega)
  have h := mono y (show j+1 ≤ b by omega)
  rw [wt] at h
  apply Classical.byContradiction
  intro e
  rw [ite_eq_right e] at h
  omega

private theorem tail_bound (y : Row) (w : Nat) (h : ∀ i, (w:Int) ≤ i → y i = cb i)
    (b : Nat) : wt y b ≤ wt y w := by
  induction b with
  | zero => simp [wt]
  | succ b ih =>
    by_cases l : b+1 ≤ w
    · exact mono y l
    rw [wt,ite_eq_left (h b (by omega)),Nat.add_zero]
    exact ih

theorem locks_of_local (k : Nat) (h : LocalGrowth k) : SparseLocks k := by
  obtain ⟨T,W,_,f⟩ := h
  intro y w front right few
  let z := iterPred y w T
  have e : evol z T = y := evol_iterPred y w (fun i hi => right i (by omega)) T
  by_cases hit : ∃ L, Lock z L
  · obtain ⟨L,p⟩ := hit
    exact ⟨T,z,L,e,p⟩
  have many := f z (fun L p => hit ⟨L,p⟩) T (Nat.le_refl _) (e.symm ▸ front)
  rw [e] at many
  have := tail_bound y w right W
  omega

def Same (w : Nat) (x y : Row) : Prop := ∀ i, 0 ≤ i → i < (w:Int) → x i = y i

/-- A bound depending on finitely many bits can be made uniform by binary splitting. -/
private theorem finite_bound (w : Nat) (P : Row → Nat → Prop) (h : ∀ y, ∃ t, P y t)
    (dep : ∀ y z, Same w z y → ∀ t, P y t → P z t) :
    ∃ M, ∀ z, ∃ t, t ≤ M ∧ P z t := by
  suffices s : ∀ d i : Nat, i+d=w → ∀ y : Row, ∃ M, ∀ z, Same i z y → ∃ t, t ≤ M ∧ P z t by
    obtain ⟨M,H⟩ := s w 0 (by omega) cb
    exact ⟨M,fun z => H z (by intro j l r; omega)⟩
  intro d
  induction d with
  | zero =>
    intro i e y
    obtain ⟨t,p⟩ := h y
    exact ⟨t,fun z q => ⟨t,Nat.le_refl _,dep y z (by simpa [← e] using q) t p⟩⟩
  | succ d ih =>
    intro i e y
    let set (b : Bool) : Row := fun j => if j=i then b else y j
    obtain ⟨a,ha⟩ := ih (i+1) (by omega) (set false)
    obtain ⟨b,hb⟩ := ih (i+1) (by omega) (set true)
    refine ⟨max a b,?_⟩
    intro z q
    have ext : Same (i+1) z (set (z i)) := by
      intro j l r
      by_cases u : j = (i:Int)
      · simp [set,u]
      · simpa [set,u] using q j l (by omega)
    cases v : z i <;> rw [v] at ext
    · obtain ⟨t,g,p⟩ := ha z ext
      exact ⟨t,by omega,p⟩
    · obtain ⟨t,g,p⟩ := hb z ext
      exact ⟨t,by omega,p⟩

def cut (w : Nat) (y : Row) : Row := fun i => if 0 ≤ i ∧ i < (w:Int) then y i else cb i

private theorem bounded (k : Nat) (h : SparseLocks k) (w : Nat) :
    ∃ M, ∀ y, ∃ t, t ≤ M ∧ (Front (cut w y) → wt (cut w y) w ≤ k → Hit (cut w y) t) := by
  apply finite_bound w
  · intro y
    by_cases a : Front (cut w y) ∧ wt (cut w y) w ≤ k
    · obtain ⟨t,p⟩ := h (cut w y) w a.1
        (by intro i hi; simp [cut,show ¬i < (w:Int) by omega]) a.2
      exact ⟨t,fun _ _ => p⟩
    exact ⟨0,fun f p => False.elim (a ⟨f,p⟩)⟩
  · intro y z q t p
    have e : cut w z = cut w y := by
      funext i
      by_cases b : 0 ≤ i ∧ i < (w:Int)
      · simp [cut,b,q i b.1 b.2]
      simp only [cut,ite_eq_right b]
    rw [e]
    exact p

private theorem cut_wt (y : Row) (n w : Nat) (h : n ≤ w) : wt (cut w y) n = wt y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wt,wt,ih (by omega)]
    simp [cut,show (n:Int) < (w:Int) by omega]

/-- A finite locked model rules out the same prefix followed by a long
    clean gap on *any* history from an unlocked row. -/
theorem next_mismatch (x : Row) (un : ∀ L, ¬ Lock x L) (t s w b : Nat) (st : s ≤ t)
    (big : w+3*s+2 ≤ b) (front : Front (evol x t)) (hit : Hit (cut w (evol x t)) s) :
    wt (evol x t) w < wt (evol x t) b := by
  obtain ⟨z,L,p,hl⟩ := hit
  have clean : ∀ i, (w:Int) ≤ i → evol z s i = cb i := by
    intro i h
    rw [p]
    simp [cut,show ¬i < (w:Int) by omega]
  have loc := lock_pos_le_of_cb_right s z ((w:Int)-1) L (fun i hi => clean i (by omega)) hl
  have e : evol (evol x (t-s)) s = evol x t := by
    rw [← Rule30CheckerboardPerturbationCones.evol_add,show t-s+s=t by omega]
  apply Classical.byContradiction
  intro g
  have gap := constant (evol x t) (show wt (evol x t) b ≤ wt (evol x t) w by omega)
  apply un _
  apply lock_run x (t-s) L
  apply evol_lock_of_screened_cluster s _ z ((w:Int)-1) L (by omega) _ _ _ hl
  · intro i hi
    rw [e,p]
    by_cases a : i<0
    · simp [cut,front.1 i a,show ¬ 0 ≤ i by omega]
    simp [cut,show 0 ≤ i by omega,show i < (w:Int) by omega]
  · intro i h r
    rw [e]
    exact gap i (by omega) (by omega)
  · intro i h _
    exact clean i (by omega)

theorem local_of_locks (k : Nat) (h : SparseLocks k) : LocalGrowth k := by
  induction k with
  | zero =>
    refine ⟨0,2,by decide,?_⟩
    intro x _ t _ f
    rcases f.2 with a|a <;> simp [wt,a] <;> omega
  | succ k ih =>
    obtain ⟨T,W,w,F⟩ := ih (fun y n fr r f => h y n fr r (by omega))
    obtain ⟨M,G⟩ := bounded (k+1) h W
    refine ⟨max T M,W+3*M+3,by omega,?_⟩
    intro x un t late front
    have a := F x un t (by omega) front
    have b := mono (evol x t) (show W ≤ W+3*M+3 by omega)
    apply Classical.byContradiction
    intro c
    obtain ⟨s,bs,H⟩ := G (evol x t)
    have f : Front (cut W (evol x t)) := by
      constructor
      · intro i hi
        simp [cut,show ¬0 ≤ i by omega]
      simpa [cut,show 0 < W by omega,show 1 < (W:Int) by omega] using front.2
    have v := next_mismatch x un t s W (W+3*M+3) (by omega) (by omega) front
      (H f (by rw [cut_wt _ _ _ (Nat.le_refl _)]; omega))
    omega

/-- For each k separately. No conjecture about larger weights is needed. -/
theorem weight_equivalence (k : Nat) : SparseLocks k ↔ LocalGrowth k :=
  ⟨local_of_locks k,locks_of_local k⟩

theorem full_equivalence : (∀ k, SparseLocks k) ↔ ∀ k, LocalGrowth k := by
  simp only [weight_equivalence]

def ByTime (k T : Nat) : Prop :=
  ∀ (y : Row) (w : Nat), Front y → (∀ i, (w:Int) ≤ i → y i = cb i) →
    wt y w ≤ k → ∃ t, t ≤ T ∧ Hit y t

def Forces (k T W : Nat) : Prop :=
  ∀ x : Row, (∀ L, ¬ Lock x L) → ∀ t : Nat, T ≤ t →
    Front (evol x t) → k < wt (evol x t) W

/-- In the reverse direction any successful window works. -/
theorem byTime_of_forces (k T W : Nat) (f : Forces k T W) : ByTime k T := by
  intro y w front right few
  let z := iterPred y w T
  have e : evol z T = y := evol_iterPred y w (fun i hi => right i (by omega)) T
  by_cases hit : ∃ L, Lock z L
  · obtain ⟨L,p⟩ := hit
    exact ⟨T,Nat.le_refl _,z,L,e,p⟩
  have many := f z (fun L p => hit ⟨L,p⟩) T (Nat.le_refl _) (e.symm ▸ front)
  rw [e] at many
  have := tail_bound y w right W
  omega

/-- Every additional mismatch costs at most one screening cone.
    The time bound stays *the same* through all k iterations. -/
theorem forces_of_byTime (k T : Nat) (h : ByTime k T) :
    Forces k T (2+k*(3*T+2)) := by
  induction k with
  | zero =>
    intro x _ t _ f
    rcases f.2 with a|a <;> simp [wt,a] <;> omega
  | succ k ih =>
    have prev := ih (fun y n fr r f => h y n fr r (by omega))
    intro x un t late front
    rw [Nat.succ_mul]
    let w := 2+k*(3*T+2)
    have L : 2 ≤ w := by unfold w; omega
    have a : k < wt (evol x t) w := prev x un t late front
    by_cases small : wt (evol x t) w ≤ k+1
    · have fr : Front (cut w (evol x t)) := by
        constructor
        · intro i hi
          simp [cut,show ¬0 ≤ i by omega]
        simpa [cut,show 0 < w by omega,show 1 < (w:Int) by omega] using front.2
      obtain ⟨s,le,H⟩ := h (cut w (evol x t)) w fr
        (by intro i hi; simp [cut,show ¬i < (w:Int) by omega])
        (by rw [cut_wt _ _ _ (Nat.le_refl _)]; exact small)
      have v := next_mismatch x un t s w (2+(k*(3*T+2)+(3*T+2))) (by omega)
        (by unfold w; omega) front H
      omega
    have v := mono (evol x t) (show w ≤ 2+(k*(3*T+2)+(3*T+2)) by unfold w; omega)
    omega

theorem same_deadline (k T : Nat) : ByTime k T ↔ ∃ W, Forces k T W :=
  ⟨fun h => ⟨_,forces_of_byTime k T h⟩,
   fun ⟨W,f⟩ => byTime_of_forces k T W f⟩

theorem uniform_deadline (k : Nat) : SparseLocks k ↔ ∃ T, ByTime k T := by
  constructor
  · intro h
    obtain ⟨T,W,_,f⟩ := local_of_locks k h
    exact ⟨T,byTime_of_forces k T W f⟩
  rintro ⟨T,g⟩ y w f r a
  obtain ⟨t,_,p⟩ := g y w f r a
  exact ⟨t,p⟩

end Ruliology.CellularAutomata.Rule30Bridge

import Continuation

/-!
# From a branch, or a tree of branches, to different centre futures

For each pair only one of the two rows needs to see the first departure.
The reference, depth and side with a visible arrival may change per pair.
-/
namespace SplitForecast.Families
open Recurrent Visibility

def Apart (a b : Film) : Prop :=
  ∃ d, Departure (west a) (west b) d ∧ (Visible a d ∨ Visible b d)

def Batch (x : Film) (ages : List Nat) : Prop :=
  ages.Pairwise (fun i j => Apart (shift x i) (shift x j))

def Period (x : Film) (T P : Nat) := ∀ t ≥ T, x (t+P) 0 = x t 0

def phase (T P t : Nat) := if t < T then t else T + (t-T)%P

variable {x a b : Film} {T P d e : Nat} {R : Word}

theorem apart_differs (ha : Rule a) (hb : Rule b) (s : Apart a b) :
    ¬ (∀ t, a t 0 = b t 0) := by
  rintro eq
  obtain ⟨j,⟨p,n⟩,v|v⟩ := s
  · exact n (v b hb p (fun t _ => eq t))
  · exact n (v a ha (fun i hi => (p i hi).symm) (fun t _ => (eq t).symm)).symm

theorem earlier (u : Departure (west a) R d) (v : Prefix (west b) R (d+1)) :
    Departure (west a) (west b) d := by
  refine ⟨fun j hj => (u.1 j hj).trans (v j (by omega)).symm,?_⟩
  exact fun h => u.2 (h.trans (v d (by omega)))

/-- A row at the deeper departure may see the split even if the shallower
row itself does not. -/
theorem chain (u : Departure (west a) R d) (v : Departure (west b) R e)
    (h : d < e) (vis : Visible a d ∨ Visible b d) : Apart a b :=
  ⟨d,earlier u (fun j hj => v.1 j (by omega)), vis⟩

theorem periodic_move (per : Period x T P) (s : Nat) (hs : T ≤ s) (n : Nat) :
    x (s+P*n) 0 = x s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega),ih]

theorem equal_mod (per : Period x T P) {s t : Nat} (hs : T ≤ s) (ht : T ≤ t)
    (eq : s % P = t % P) (j : Nat) : shift x s j 0 = shift x t j 0 := by
  have a := Nat.mod_add_div s P
  have b := Nat.mod_add_div t P
  unfold shift
  rw [← periodic_move per (s+j) (by omega) (t/P), ← periodic_move per (t+j) (by omega) (s/P)]
  apply congrArg (fun t => x t 0)
  omega

theorem phase_eq (per : Period x T P) (s j : Nat) :
    shift x s j 0 = shift x (phase T P s) j 0 := by
  unfold phase shift
  split
  · rfl
  · have v := Nat.mod_add_div (s-T) P
    rw [← periodic_move per (T+(s-T)%P+j) (by omega) ((s-T)/P)]
    apply congrArg (fun t => x t 0)
    omega

/-- No restriction on how many different references are used. -/
theorem batch_bound (hx : Rule x) (hp : 0 < P) (per : Period x T P)
    {ages : List Nat} (cert : Batch x ages) : ages.length ≤ T+P := by
  have distinct : (ages.map (phase T P)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ cert
    intro i j s eq
    apply apart_differs (shift_rule hx i) (shift_rule hx j) s
    intro k
    rw [phase_eq per i k,phase_eq per j k,eq]
  have h := distinct.length_le_of_subset (l₂:=List.range (T+P)) (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    apply List.mem_range.mpr
    have m := Nat.mod_lt (i-T) hp
    unfold phase
    split <;> omega)
  simpa using h

theorem many_batches (hx : Rule x) (many : ∀ n, ∃ ages, n < ages.length ∧ Batch x ages)
    (t p : Nat) (hp : 0 < p) : ¬ Period x t p := by
  intro per
  obtain ⟨l,h,v⟩ := many (t+p)
  exact Nat.not_lt_of_le (batch_bound hx hp per v) h

/-- A fresh reference may be chosen for each finite family. -/
theorem many_references (hx : Rule x)
    (many : ∀ n : Nat, ∃ (r : Word) (t w : Nat → Nat),
      (∀ i < n, Departure (west (shift x (t i))) r (w i) ∧ Visible (shift x (t i)) (w i)) ∧
      ∀ i j, i < j → j < n → w i < w j)
    (T P : Nat) (hp : 0 < P) : ¬ Period x T P := by
  apply many_batches hx _ T P hp
  intro n
  obtain ⟨r,t,w,v,g⟩ := many (n+1)
  refine ⟨(List.range (n+1)).map t,by simp,?_⟩
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j hi hj lt
  have a := v i (List.mem_range.mp hi)
  have b := v j (List.mem_range.mp hj)
  exact chain a.1 b.1 (g i j lt (List.mem_range.mp hj)) (Or.inl a.2)

/-- In the same phase of an eventual period, any split is necessarily
invisible on BOTH sides. The earlier gate histories coincide and the two
white arrivals use opposite east neighbours. -/
theorem hidden_split (ha : Rule a) (hb : Rule b) (eq : ∀ t, a t 0 = b t 0)
    (u : Departure (west a) (west b) d) :
    ¬ Visible a d ∧ ¬ Visible b d ∧ Prefix (gate a) (gate b) d ∧
    a d 0 = false ∧ b d 0 = false ∧ a d 1 ≠ b d 1 := by
  have n : ¬ (Visible a d ∨ Visible b d) :=
    fun v => apart_differs ha hb ⟨d,u,v⟩ eq
  have g := mt (digit_iff ha hb u.1 (fun t _ => eq t)).mpr u.2
  refine ⟨fun v => n (Or.inl v),fun v => n (Or.inr v),
          (prefix_iff ha hb (fun t _ => eq t)).mp u.1,?_⟩
  have z := eq d
  unfold gate at g
  cases h : a d 0 <;> simp_all

/-- One fixed reference suffices under the simpler hypothesis of unbounded
visible depths. No recurrence at any particular depth is required. -/
theorem one_reference (hx : Rule x)
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west (shift x t)) R d ∧ Visible (shift x t) d)
    (T P : Nat) (hp : 0 < P) : ¬ Period x T P := by
  let w (n : Nat) := Classical.choose (h n)
  have spec (n : Nat) := Classical.choose_spec (h n)
  let t (n : Nat) := Classical.choose (spec n).2
  let next (n : Nat) := w n + 1
  let idx : Nat → Nat := Nat.rec 0 (fun _ z => next z)
  have step (i : Nat) : w (idx i) < w (idx (i+1)) := by
    have a : next (idx i) ≤ w (next (idx i)) := (spec _).1
    exact a
  apply many_references hx _ T P hp
  intro n
  refine ⟨R,fun i => t (idx i),fun i => w (idx i),fun i _ =>
    Classical.choose_spec (spec (idx i)).2,?_⟩
  intro i j lt _
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst i; exact step j
    exact Nat.lt_trans (ih (by omega) (by omega)) (step j)

end SplitForecast.Families

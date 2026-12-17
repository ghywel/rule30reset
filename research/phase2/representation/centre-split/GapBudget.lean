import Boundary

/-!
# Splits along one western word beside an alternating pin

Depth d denotes site −(d+1). Given an alternating pin, a first difference at
depth d must coincide with a first difference of the eastern gate at a white
tick d. A prefix tree of possible western words therefore inherits the
branching restrictions of the nine-pair kick grammar.

The input Legal is the gap constraint of Rule30PeriodTwoWidth13, allowing
an arbitrary starting phase. See Rule30UniformEntry.gate_words and nine_pairs
for the external justification from white sample 35. No kit import is needed
for the conditional result below.
-/

namespace SplitForecast.GapBudget

/-- First coordinate 0 before the first kick, 1 after the first kick and
otherwise the previous gap. Second coordinate counts trailing non-kicks. -/
abbrev State := Fin 6 × Fin 5

def allowed (q : State) (b : Bool) : Bool :=
  if !b then q.2.val < 4
  else
    let gap := q.2.val + 1
    if q.1.val = 0 then true
    else if q.1.val = 1 then 2 ≤ gap
    else [(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)].contains
      (q.1.val, gap)

def move (q : State) (b : Bool) : State :=
  if b then (if q.1.val = 0 then 1 else ⟨q.2.val+1, by omega⟩, 0)
  else (q.1, ⟨(q.2.val+1)%5, by omega⟩)

def walk (g : Row) : Nat → State
  | 0 => (0,0)
  | i+1 => move (walk g i) (g i)

def Legal (g : Row) := ∀ i, allowed (walk g i) (g i) = true

def choice (q : State) := allowed q false && allowed q true
def twoBack (q : State) := q.1.val != 0 && q.2.val == 1

/-- Rows indexed by previous gap, columns by trailing non-kicks. -/
def credit (q : State) : Nat :=
  [[17,15,13,11,9], [8,10,7,5,3], [4,6,3,5,3], [0,2,3,1,3],
    [2,4,5,7,9], [4,6,3,1,3]][q.1.val]![q.2.val]!

private theorem local_bound : ∀ p : Fin 6, ∀ d : Fin 5, ∀ b : Bool,
    allowed (p,d) b = true →
    4 * (choice (p,d)).toNat + (twoBack (p,d) ^^ b).toNat +
      credit (move (p,d) b) ≤ 2 + credit (p,d) := by decide +kernel

private theorem history : ∀ p : Fin 6, ∀ d : Fin 5, ∀ a b : Bool,
    allowed (p,d) a = true → allowed (move (p,d) a) b = true →
      twoBack (move (move (p,d) a) b) = a := by decide +kernel

def count (b : Row) (n : Nat) := ((List.range n).filter b).length

private theorem add_one (b : Row) (n : Nat) :
    count b (n+1) = count b n + (b n).toNat := by
  unfold count
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : b n <;> simp [h]

def defects (g : Row) (m : Nat) := count (fun j => g j ^^ g (j+2)) (m-2)

/-- Each possible split spends four units. Each lag-two mismatch spends one.
There are two units per sample, plus the credit at the first sample. -/
theorem gate_block (g : Row) (hg : Legal g) (a m : Nat) :
    4 * count (fun i => choice (walk g (a+i))) m + defects (fun i => g (a+i)) m +
      credit (walk g (a+m)) ≤ 2*m + credit (walk g a) := by
  induction m with
  | zero => simp [count,defects]
  | succ m ih =>
    have h := local_bound (walk g (a+m)).1 (walk g (a+m)).2 (g (a+m)) (hg (a+m))
    have d : defects (fun i => g (a+i)) (m+1) ≤ defects (fun i => g (a+i)) m +
        (twoBack (walk g (a+m)) ^^ g (a+m)).toNat := by
      unfold defects
      by_cases lo : m < 2
      · rw [show m+1-2=0 by omega, show m-2=0 by omega]
        omega
      obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
      rw [show j+2+1-2=j+1 by omega,show j+2-2=j by omega,add_one]
      have past : twoBack (walk g (a+(j+2))) = g (a+j) :=
        history (walk g (a+j)).1 (walk g (a+j)).2 (g (a+j)) (g (a+j+1)) (hg _) (hg _)
      rw [past]
      exact Nat.le_refl _
    rw [add_one, ← Nat.add_assoc,walk]
    change 4 * (choice (walk g (a+m))).toNat +
      (twoBack (walk g (a+m)) ^^ g (a+m)).toNat +
      credit (move (walk g (a+m)) (g (a+m))) ≤ 2 + credit (walk g (a+m)) at h
    omega

theorem gate_budget (g : Row) (hg : Legal g) (m : Nat) :
    4 * count (fun i => choice (walk g i)) m + defects g m + credit (walk g m)
      ≤ 2*m + 17 := by
  have h := gate_block g hg 0 m
  rw [show credit (walk g 0) = 17 by rfl] at h
  simpa using h

private theorem walk_agrees (g h : Row) (m : Nat)
    (eq : ∀ i < m, g i = h i) : walk g m = walk h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walk,walk,ih (fun i hi => eq i (by omega)),eq m (by omega)]

theorem gate_split {g h : Row} {i : Nat} (ag : Legal g) (ah : Legal h)
    (eq : ∀ j < i, g j = h j) (ne : g i ≠ h i) : choice (walk g i) = true := by
  have a := ag i
  have b := ah i
  rw [← walk_agrees g h i eq] at b
  unfold choice
  cases u : g i <;> cases v : h i <;> simp_all

/-- The first difference of the two western words occurs at site −(d+1). -/
def FirstWest (x y : Film) (d : Nat) : Prop :=
  (∀ j : Nat, j < d → x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1)) ∧
  x 0 (-(d:Int)-1) ≠ y 0 (-(d:Int)-1)

private theorem xor_eq (a b c : Bool) : ((a ^^ c) = (b ^^ c)) ↔ a = b := by
  cases c <;> simp

private theorem west_ray {x y : Film} {d : Nat} (rx : Rule x) (ry : Rule y)
    (pin : ∀ t, x t 0 = y t 0) (w : FirstWest x y d) :
    ∀ t j : Nat, t+j ≤ d →
    (x t (-(j:Int)-1) = y t (-(j:Int)-1) ↔ t+j < d) := by
  intro t
  induction t with
  | zero =>
    intro j hj
    by_cases ht : j < d
    · exact ⟨fun _ => by omega, fun _ => w.1 j ht⟩
    · have hjd : j = d := by omega
      subst j
      simp [w.2]
  | succ t ih =>
    intro j hj
    have right : x t (-(j:Int)-1+1) = y t (-(j:Int)-1+1) := by
      by_cases h : j = 0
      · subst j; exact pin t
      rw [show -(j:Int)-1+1 = -((↑(j-1)):Int)-1 by omega]
      exact (ih _ (by omega)).mpr (by omega)
    rw [rx, ry, right, (ih j (by omega)).mpr (by omega), xor_eq,
        show -(j:Int)-1-1 = -((↑(j+1)):Int)-1 by omega, ih (j+1) (by omega)]
    omega

/-- Phase e gives the offset of the first white tick. -/
def Alt (x : Film) (e : Fin 2) :=
  ∀ t : Nat, x t 0 = decide (t % 2 ≠ e.val)

def gate (x : Film) (e : Fin 2) (i : Nat) := x (2*i+e.val) 1

def Admissible (x : Film) (e : Fin 2) := Rule x ∧ Alt x e ∧ Legal (gate x e)

def Fork (x : Film) (e : Fin 2) (d : Nat) :=
  ∃ y : Film, Admissible y e ∧ FirstWest x y d

private theorem masks (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    a = c ↔ b = d := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A fork at western depth d is possible only on a white tick where both
continuations of the eastern gate are legal under the nine-pair grammar. -/
theorem fork_implies_choice {x : Film} {e : Fin 2} {d : Nat}
    (ax : Admissible x e) (f : Fork x e d) :
    d % 2 = e.val ∧ choice (walk (gate x e) (d/2)) = true := by
  obtain ⟨y,ay,w⟩ := f
  have pin (t : Nat) : x t 0 = y t 0 := by rw [ax.2.1, ay.2.1]
  have atPin (t : Nat) (ht : t ≤ d) :
      ((x t 0 || x t 1) = (y t 0 || y t 1)) ↔ t < d := by
    have a := pin (t+1)
    rw [ax.1 t 0, ay.1 t 0] at a
    exact (masks _ _ _ _ a).symm.trans (west_ray ax.1 ay.1 pin w t 0 ht)
  have ph : d % 2 = e.val := by
    by_cases h : d % 2 = e.val
    · exact h
    have u := atPin d (by omega)
    simp [ax.2.1 d,ay.2.1 d,h] at u
  have gateTest (i : Nat) (hi : 2*i+e.val ≤ d) :
      (gate x e i = gate y e i) ↔ 2*i + e.val < d := by
    have r : (2*i + e.val)%2=e.val := by omega
    have a := atPin (2*i+e.val) hi
    simpa [gate,ax.2.1 (2*i+e.val),ay.2.1 (2*i+e.val),r] using a
  refine ⟨ph,gate_split ax.2.2 ay.2.2 (fun i hi =>
    (gateTest i (by omega)).mpr (by omega)) ?_⟩
  rw [Ne,gateTest (d/2) (by omega)]
  omega

/-- B can record any subset of witnessed branch depths. The count is the
length of the finite list of distinct flagged depths below the horizon. -/
theorem west_block {x : Film} {e : Fin 2} (ax : Admissible x e)
    (B : Row) (s m : Nat) (hb : ∀ d < 2*m, B d = true → Fork x e (2*s+d)) :
    4 * count B (2*m) + defects (fun i => gate x e (s+i)) m ≤ 2*m + credit (walk (gate x e) s) := by
  have sub : count B (2*m) ≤ count (fun i => choice (walk (gate x e) (s+i))) m := by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      have before := ih (fun d hd => hb d (by omega))
      have single : (B (2*m)).toNat + (B (2*m+1)).toNat ≤
          (choice (walk (gate x e) (s+m))).toNat := by
        have a (j : Nat) (h : j<2) (on : B (2*m+j)=true) :
            j = e.val ∧ choice (walk (gate x e) (s+m)) = true := by
          have z := fork_implies_choice ax (hb _ (by omega) on)
          rwa [show (2*s+(2*m+j))%2=j by omega, show (2*s+(2*m+j))/2=s+m by omega] at z
        cases he : B (2*m) <;> cases ho : B (2*m+1)
        · simp
        · simp [(a 1 (by decide) ho).2]
        · simp [(a 0 (by decide) he).2]
        · have := (a 0 (by decide) he).1
          have := (a 1 (by decide) ho).1
          omega
      rw [show 2*(m+1)=2*m+1+1 by omega,add_one,add_one,add_one]
      omega
  have h := gate_block (gate x e) ax.2.2 s m
  omega

theorem west_budget {x : Film} {e : Fin 2} (ax : Admissible x e)
    (B : Row) (m : Nat) (hb : ∀ d < 2*m, B d = true → Fork x e d) :
    4 * count B (2*m) + defects (gate x e) m ≤ 2*m + 17 := by
  have h := west_block ax B 0 m (by simpa using hb)
  rw [show credit (walk (gate x e) 0) = 17 by rfl] at h
  simpa using h

private theorem at_black {x : Film} {e : Fin 2} (ax : Admissible x e)
    (t : Nat) (h : t%2 ≠ e.val) : x t (-1) = true := by
  have hit := ax.1 t 0
  rw [ax.2.1 (t+1), ax.2.1 t, decide_eq_true h,
    decide_eq_false (show ¬(t+1)%2 ≠ e.val by omega)] at hit
  change false = (x t (-1) ^^ (true || x t 1)) at hit
  cases q : x t (-1) <;> simp_all

private theorem at_white {x : Film} {e : Fin 2} (ax : Admissible x e)
    (t : Nat) (h : t%2 = e.val) (a : x t (-1) = true) : x t 1 = false := by
  have hit := ax.1 t 0
  rw [ax.2.1 (t+1), ax.2.1 t, decide_eq_false (show ¬t%2 ≠ e.val by omega),
    decide_eq_true (show (t+1)%2 ≠ e.val by omega)] at hit
  change true = (x t (-1) ^^ (false || x t 1)) at hit
  rw [a] at hit
  simpa using hit

private theorem pinch {x : Film} {e : Fin 2} (ax : Admissible x e) (t : Nat) :
    (x t (-1) || x t 0) = x t (-1) := by
  rw [ax.2.1 t]
  by_cases h : t%2=e.val
  · simp [h]
  simp [at_black ax t h]

private theorem early_gate {g : Row} (l : Legal g)
    (a : ∀ i < 5, g i = false) : False := by
  have h := l 4
  rw [walk_agrees g (fun _ => false) 4 (fun i hi => a i (by omega)), a 4 (by decide)] at h
  contradiction

private theorem pulse {x : Film} {e : Fin 2} (ax : Admissible x e)
    (z : e.val = 0) (a : ∀ t < 9, x t (-1) = true) : False := by
  refine early_gate ax.2.2 ?_
  intro i h
  exact at_white ax _ (by omega) (a _ (by omega))

/-- Nine western digits already determine the phase among admissible rows. -/
theorem phase_of_nine {x y : Film} {e f : Fin 2} (ax : Admissible x e) (ay : Admissible y f)
    (west : ∀ j : Nat, j < 9 → x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1)) : e = f := by
  have common : ∀ t j : Nat, t+j < 9 → x t (-(j:Int)-1) = y t (-(j:Int)-1) := by
    intro t
    induction t with
    | zero => simpa using west
    | succ t ih =>
      intro j hj
      rw [ax.1,ay.1,show -(j:Int)-1-1 = -((↑(j+1)):Int)-1 by omega,
        ih (j+1) (by omega)]
      by_cases zero : j=0
      · subst j
        change (_ ^^ (x t (-1) || x t 0)) = (_ ^^ (y t (-1) || y t 0))
        rw [pinch ax,pinch ay]
        have a : x t (-1) = y t (-1) := ih 0 (by omega)
        rw [a]
      rw [ih j (by omega),show -(j:Int)-1+1 = -((↑(j-1)):Int)-1 by omega,
        ih (j-1) (by omega)]
  by_cases h : e.val=f.val
  · exact Fin.ext h
  have both (t : Nat) (ht : t<9) : x t (-1) = true ∧ y t (-1) = true := by
    have a : x t (-1) = y t (-1) := common t 0 (by omega)
    by_cases he : t%2=e.val
    · have b := at_black ay t (by omega)
      exact ⟨a.trans b,b⟩
    have b := at_black ax t he
    exact ⟨b,a.symm.trans b⟩
  by_cases hz : e.val = 0
  · exact False.elim (pulse ax hz (fun t ht => (both t ht).1))
  exact False.elim (pulse ay (by omega) (fun t ht => (both t ht).2))

/-- A reference need not be an initial state of a film. -/
def Matches (r : Row) (x : Film) (n : Nat) :=
  ∀ j : Nat, j < n → r j = x 0 (-(j:Int)-1)

def Leaves (r : Row) (d : Nat) :=
  ∃ (x : Film) (e : Fin 2), Admissible x e ∧ Matches r x d ∧ r d ≠ x 0 (-(d:Int)-1)

private theorem trim (B : Row) (n : Nat) :
    count B n ≤ count (fun d => decide (9 ≤ d) && B d) n + min 9 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [add_one,add_one]
    by_cases h : 9 ≤ n
    · simp only [decide_eq_true h,Bool.true_and]; omega
    simp only [decide_eq_false h,Bool.false_and]
    cases B n <;> simp <;> omega

private theorem seen_kick {g : Row} (hg : Legal g) (a : Nat) (ha : 5 ≤ a) :
    (walk g a).1.val ≠ 0 := by
  have wait (i : Nat) (p : (walk g i).1.val = 0) : (walk g i).2.val = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ok := hg i
      rw [walk] at p ⊢
      cases h : g i
      · simp [move,h] at p ⊢
        simp [allowed,h] at ok
        have := ih (by simp [p])
        omega
      simp only [move,h,↓reduceIte] at p
      split at p <;> simp at p <;> omega
  exact fun p => by have := wait a p; omega

private theorem after_kick {g : Row} (hg : Legal g) (a : Nat) (ha : 5 ≤ a) :
    credit (walk g a) ≤ 10 := by
  have bound : ∀ p : Fin 6, ∀ j : Fin 5, p.val ≠ 0 → credit (p,j) ≤ 10 := by decide +kernel
  exact bound _ _ (seen_kick hg a ha)

private theorem to_fork {x : Film} {e : Fin 2} {r : Row} {d n : Nat}
    (ax : Admissible x e) (ext : Matches r x n) (nine : 9 ≤ d) (hd : d < n)
    (leaves : Leaves r d) : Fork x e d := by
  obtain ⟨y,f,ay,p,v⟩ := leaves
  have pref (j : Nat) (hj : j < d) :
      x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1) :=
    (ext j (by omega)).symm.trans (p j hj)
  have := phase_of_nine ax ay (fun j hj => pref j (by omega))
  subst f
  exact ⟨y,ay,pref,by rw [← ext d hd]; exact v⟩

/-- A kick has occurred. If there was only one, at least two zeros followed it. -/
private def pastStart (q : State) :=
  q.1.val ≠ 0 ∧ (q.1.val = 1 → 2 ≤ q.2.val)

private theorem late_state : ∀ p : Fin 6, ∀ j : Fin 5, ∀ b c : Bool,
    p.val ≠ 0 → allowed (p,j) b = true → allowed (move (p,j) b) c = true →
    pastStart (move (move (p,j) b) c) := by
  unfold pastStart
  decide +kernel

private theorem no_three_choices : ∀ p : Fin 6, ∀ j : Fin 5, ∀ b c : Bool,
    pastStart (p,j) → choice (p,j) = true → choice (move (p,j) b) = true →
    choice (move (move (p,j) b) c) = true → False := by
  unfold pastStart
  decide +kernel

theorem no_three_samples {g : Row} (hg : Legal g) {i : Nat} (hi : 7 ≤ i)
    (u : choice (walk g i) = true) (v : choice (walk g (i+1)) = true)
    (w : choice (walk g (i+2)) = true) : False := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  have state : pastStart (walk g (j+2)) :=
    late_state (walk g j).1 (walk g j).2 (g j) (g (j+1)) (seen_kick hg j (by omega))
      (hg j) (hg (j+1))
  exact no_three_choices (walk g (j+2)).1 (walk g (j+2)).2 (g (j+2)) (g (j+3))
    state u v w

/-- Three departures and one matching row suffice. No prior choice of centre
phase is needed. Depth 14 corresponds to the earliest excluded sample, seven. -/
theorem no_three_departures {x : Film} {e : Fin 2} {r : Row} {d : Nat}
    (ax : Admissible x e) (hd : 14 ≤ d) (ext : Matches r x (d+5))
    (f0 : Leaves r d) (f1 : Leaves r (d+2)) (f2 : Leaves r (d+4)) : False := by
  have u := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f0)).2
  have v := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f1)).2
  have w := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f2)).2
  rw [show (d+2)/2=d/2+1 by omega] at v
  rw [show (d+4)/2=d/2+2 by omega] at w
  exact no_three_samples ax.2.2 (by omega) u v w

/-- Local bound on [2a,2a+2m) from depth 10 onwards. B flags offsets in
the block. One deeper witness suffices, however far out the block lies. -/
theorem reference_block {x : Film} {e : Fin 2} {r : Row}
    (ax : Admissible x e) (B : Row) (a m : Nat) (ha : 5 ≤ a)
    (ext : Matches r x (2*a+2*m))
    (hb : ∀ d < 2*m, B d = true → Leaves r (2*a+d)) :
    4 * count B (2*m) + defects (fun i => gate x e (a+i)) m ≤ 2*m + 10 := by
  have h := west_block ax B a m (fun d hd on =>
    to_fork ax ext (by omega) (by omega) (hb d hd on))
  have := after_kick ax.2.2 a ha
  omega

/-- No common initial centre colour is assumed. One admissible extension at
this horizon suffices. All depths from nine on have to share its phase. -/
theorem reference_budget {x : Film} {e : Fin 2} {r : Row}
    (ax : Admissible x e) (B : Row) (m : Nat) (ext : Matches r x (2*m))
    (hb : ∀ d < 2*m, B d = true → Leaves r d) :
    4 * count B (2*m) + defects (gate x e) m ≤ 2*m + 53 := by
  have deep := west_budget ax (fun d => decide (9 ≤ d) && B d) m
  have hit : 4 * count (fun d => decide (9 ≤ d) && B d) (2*m) +
      defects (gate x e) m ≤ 2*m + 17 := by
    apply deep
    intro d hd on
    simp at on
    obtain ⟨nine,hb'⟩ := on
    exact to_fork ax ext nine hd (hb d hd hb')
  have := trim B (2*m)
  omega

/-- Uniform bound for any one reference with departures at unbounded depths.
The deeper witness supplies an extension crossing the current horizon. -/
theorem unbounded_budget {r : Row} (deep : ∀ n, ∃ d ≥ n, Leaves r d)
    (B : Row) (m : Nat) (hb : ∀ d < 2*m, B d = true → Leaves r d) :
    4 * count B (2*m) ≤ 2*m + 53 := by
  obtain ⟨d,hd,x,e,ax,p,_⟩ := deep (2*m)
  have h := reference_budget (r := r) ax B m (fun j hj => p j (by omega)) hb
  omega

end SplitForecast.GapBudget

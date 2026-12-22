module

public import Three

/-!
# Only the west can force the centre

C is site 0 and W is site -1. A centre interruption into tick t+1 is a white centre at t
and t+1. While there is none, the centre is a function of the west alone: it turns black
after a white tick, and after a black tick it is the complement of W. So the left half-row
and the centre colour at one tick determine every site up to 0 until the next interruption
(`shadow_eq`, `west_decides`). The east enters only through one demand per white tick: the
cell at +1 must be the complement of W. Some windows of demands cannot be met by any right
half (`Forbidden`, decided by `check`), and a left half-row whose shadow reads one forces an
interruption whatever the right half is (`certificate`). The right half alone never forces
one (`east_cannot_force`). `QW` asks that every history with a finite left half have a centre
interruption; it would give the single seed infinitely many (`seed_of_QW`), excluding period 2
(`no_period_two_of_QW`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.West
open Rule30Jen Rule30Realization Rule30Prize
open Ruliology.CellularAutomata.Rule30EventWords

/-- No centre interruption into the ticks `s+1, …, s+n`. -/
def Quiet (x : History) (s n : Nat) : Prop :=
  ∀ k, k < n → ¬ (x (s+k) 0 = false ∧ x (s+k+1) 0 = false)

theorem Quiet.tail {x : History} {s n : Nat} (q : Quiet x s (n+1)) : Quiet x (s+1) n := by
  intro k hk
  have := q (k+1) (by omega)
  rwa [show s+(k+1) = s+1+k by omega] at this

theorem Quiet.drop {x : History} {s m n : Nat} (q : Quiet x s (m+n)) : Quiet x (s+m) n := by
  intro k hk
  have := q (m+k) (by omega)
  rwa [show s+(m+k) = s+m+k by omega] at this

theorem centre_step {x : History} (law : Law x) (t : Nat) :
    x (t+1) 0 = rule (x t (-1)) (x t 0) (x t 1) := by
  rw [law t 0, Int.zero_sub, Int.zero_add]

/-! ## The shadow -/

/-- The left half-row at tick `t`: position `i` is site `-1-i`. -/
def left (x : History) (t : Nat) : Nat → Bool := fun i => x t (-1 - (i:Int))

/-- One tick of the left half beside a centre of colour `c`. -/
def lstep (l : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => rule (l 1) (l 0) c
  | i+1 => rule (l (i+2)) (l (i+1)) (l i)

/-- The next centre colour if no interruption occurs: black after white, and after black
the complement of the west cell. -/
def cstep (l : Nat → Bool) (c : Bool) : Bool := if c then !l 0 else true

/-- The west shadow: left half-row and centre, run with no information from the east. -/
def shadow (l : Nat → Bool) (c : Bool) : Nat → (Nat → Bool) × Bool
  | 0 => (l, c)
  | n+1 => (lstep (shadow l c n).1 (shadow l c n).2, cstep (shadow l c n).1 (shadow l c n).2)

theorem lstep_left {x : History} (law : Law x) (t : Nat) :
    lstep (left x t) (x t 0) = left x (t+1) := by
  funext i
  cases i with
  | zero =>
    show rule (x t (-1 - ((1:Nat):Int))) (x t (-1 - ((0:Nat):Int))) (x t 0)
      = x (t+1) (-1 - ((0:Nat):Int))
    rw [law t (-1 - ((0:Nat):Int))]
    rw [show (-1 - ((1:Nat):Int)) = -1 - ((0:Nat):Int) - 1 by omega,
      show (-1 - ((0:Nat):Int) + 1) = 0 by omega]
  | succ i =>
    show rule (x t (-1 - ((i+2:Nat):Int))) (x t (-1 - ((i+1:Nat):Int))) (x t (-1 - (i:Int)))
      = x (t+1) (-1 - ((i+1:Nat):Int))
    rw [law t (-1 - ((i+1:Nat):Int))]
    rw [show (-1 - ((i+2:Nat):Int)) = -1 - ((i+1:Nat):Int) - 1 by omega,
      show (-1 - ((i+1:Nat):Int) + 1) = -1 - (i:Int) by omega]

theorem cstep_left {x : History} (law : Law x) (t : Nat)
    (q : ¬ (x t 0 = false ∧ x (t+1) 0 = false)) :
    cstep (left x t) (x t 0) = x (t+1) 0 := by
  have e := centre_step law t
  unfold cstep left
  cases h0 : x t 0 with
  | true =>
    rw [e, h0, show (-1:Int) - ((0:Nat):Int) = -1 by omega]
    cases x t (-1) <;> rfl
  | false =>
    rw [h0] at q
    cases h1 : x (t+1) 0 with
    | true => rfl
    | false => exact absurd ⟨rfl, h1⟩ q

/-- **The west decides.** While the centre has no interruption, the left half-row and the
centre follow the shadow of the left half-row and centre colour at the start. -/
theorem shadow_eq {x : History} (law : Law x) {s n : Nat} (q : Quiet x s n) :
    ∀ m, m ≤ n → shadow (left x s) (x s 0) m = (left x (s+m), x (s+m) 0) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have e := ih (by omega)
    have hq := q m (by omega)
    show (lstep (shadow (left x s) (x s 0) m).1 (shadow (left x s) (x s 0) m).2,
        cstep (shadow (left x s) (x s 0) m).1 (shadow (left x s) (x s 0) m).2) = _
    rw [e]
    simp only
    rw [lstep_left law, cstep_left law _ hq]
    rfl

/-- Two quiet histories that share the left half-row and the centre colour at the start share
the centre and the left half until the end of the quiet stretch, whatever their right halves. -/
theorem west_decides {x y : History} (lx : Law x) (ly : Law y) {s s' n : Nat}
    (qx : Quiet x s n) (qy : Quiet y s' n) (hl : left x s = left y s') (hc : x s 0 = y s' 0) :
    ∀ m, m ≤ n → x (s+m) 0 = y (s'+m) 0 ∧ left x (s+m) = left y (s'+m) := by
  intro m hm
  have a := shadow_eq lx qx m hm
  have b := shadow_eq ly qy m hm
  rw [hl, hc, b] at a
  exact ⟨(Prod.mk.inj a).2.symm, (Prod.mk.inj a).1.symm⟩

/-! ## Windows that no right half can complete -/

/-- A tick seen from the west: `B` black centre, `a` white centre with white west cell,
`b` white centre with black west cell. -/
inductive Sym | B | a | b
deriving DecidableEq, Repr

def symOf (x : History) (t : Nat) : Sym :=
  if x t 0 = true then .B else if x t (-1) = true then .b else .a

theorem symOf_B {x : History} {t : Nat} (h : symOf x t = .B) : x t 0 = true := by
  unfold symOf at h
  cases h0 : x t 0 <;> cases h1 : x t (-1) <;> simp_all

theorem symOf_a {x : History} {t : Nat} (h : symOf x t = .a) :
    x t 0 = false ∧ x t (-1) = false := by
  unfold symOf at h
  cases h0 : x t 0 <;> cases h1 : x t (-1) <;> simp_all

theorem symOf_b {x : History} {t : Nat} (h : symOf x t = .b) :
    x t 0 = false ∧ x t (-1) = true := by
  unfold symOf at h
  cases h0 : x t 0 <;> cases h1 : x t (-1) <;> simp_all

/-- `x` reads the window `w` from tick `s` on. -/
def Reads (x : History) (s : Nat) : List Sym → Prop
  | [] => True
  | y :: w => symOf x s = y ∧ Reads x (s+1) w

/-- No history reads `w` with its centre free of interruptions through the tick after `w`. -/
def Forbidden (w : List Sym) : Prop :=
  ∀ x : History, Law x → ∀ s, Reads x s w → ¬ Quiet x s w.length

/-- One tick of a finite east segment (sites 1, 2, …) beside a centre of colour `c`. The last
cell is dropped, because its east neighbour is not in the segment. -/
def estep (c : Bool) : List Bool → List Bool
  | a :: b :: rest => rule c a b :: estep a (b :: rest)
  | _ => []

/-- The demands of a window on an east segment starting at site 1: at a white tick the cell at
+1 must be the complement of the west cell. -/
def meets : List Sym → List Bool → Bool
  | [], _ => true
  | .B :: w, e => meets w (estep true e)
  | .a :: w, e => e.head? == some true && meets w (estep false e)
  | .b :: w, e => e.head? == some false && meets w (estep false e)

/-- No east segment of the window's length meets its demands. -/
def check (w : List Sym) : Bool := !(allLists w.length).any (meets w)

/-- Sites `m+1, …, m+n` at tick `s`. -/
def seg (x : History) (s : Nat) (m : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x s (m+1) :: seg x s (m+1) n

theorem seg_length (x : History) (s : Nat) : ∀ (n : Nat) (m : Int), (seg x s m n).length = n := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih => intro m; simp [seg, ih]

theorem estep_seg {x : History} (law : Law x) (s : Nat) :
    ∀ (n : Nat) (m : Int), estep (x s m) (seg x s m (n+1)) = seg x (s+1) m n := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    have e := law s (m+1)
    rw [show m+1-1 = m by omega] at e
    show rule (x s m) (x s (m+1)) (x s (m+1+1)) :: estep (x s (m+1)) (seg x s (m+1) (n+1))
      = x (s+1) (m+1) :: seg x (s+1) (m+1) n
    rw [ih (m+1), e]

theorem meets_of_reads {x : History} (law : Law x) :
    ∀ (w : List Sym) (s : Nat), Reads x s w → Quiet x s w.length →
      meets w (seg x s 0 w.length) = true := by
  intro w
  induction w with
  | nil => intro _ _ _; rfl
  | cons y w ih =>
    intro s r q
    obtain ⟨hy, r⟩ := r
    have next := ih (s+1) r q.tail
    rw [← estep_seg law s w.length 0] at next
    have hd : (seg x s 0 (w.length+1)).head? = some (x s 1) := by
      simp [seg]
    have e := centre_step law s
    have q0 : ¬ (x s 0 = false ∧ x (s+1) 0 = false) := q 0 (by simp)
    show meets (y :: w) (seg x s 0 (w.length+1)) = true
    cases y with
    | B =>
      have h0 := symOf_B hy
      rw [h0] at next
      exact next
    | a =>
      obtain ⟨h0, hw⟩ := symOf_a hy
      have h1 : x (s+1) 0 = true := by
        cases h : x (s+1) 0
        · exact absurd ⟨h0, h⟩ q0
        · rfl
      have hE : x s 1 = true := by
        rw [e, h0, hw] at h1
        revert h1; cases x s 1 <;> simp [rule]
      rw [h0] at next
      simp only [meets, hd, hE, next]
      rfl
    | b =>
      obtain ⟨h0, hw⟩ := symOf_b hy
      have h1 : x (s+1) 0 = true := by
        cases h : x (s+1) 0
        · exact absurd ⟨h0, h⟩ q0
        · rfl
      have hE : x s 1 = false := by
        rw [e, h0, hw] at h1
        revert h1; cases x s 1 <;> simp [rule]
      rw [h0] at next
      simp only [meets, hd, hE, next]
      rfl

/-- **The finite test is sound**: a window that no east segment of its length completes is
forbidden in every Rule 30 history. -/
theorem forbidden_of_check {w : List Sym} (h : check w = true) : Forbidden w := by
  intro x law s r q
  have m := meets_of_reads law w s r q
  have mem := mem_allLists (seg x s 0 w.length)
  rw [seg_length] at mem
  unfold check at h
  rw [Bool.not_eq_true', List.any_eq_false] at h
  exact h _ mem m

/-- The kit's `Rule30PeriodTwo.golden` beside an alternating centre, here for every history:
two white centre ticks two apart, both with a white west cell, cannot both be followed by
black. -/
theorem golden : Forbidden [.a, .B, .a] := forbidden_of_check (by decide +kernel)

/-- The same with three, five or seven black ticks between the whites. -/
theorem odd_three : Forbidden [.a, .B, .B, .B, .a] := forbidden_of_check (by decide +kernel)
theorem odd_five : Forbidden [.a, .B, .B, .B, .B, .B, .a] := forbidden_of_check (by decide +kernel)
theorem odd_seven : Forbidden [.a, .B, .B, .B, .B, .B, .B, .B, .a] :=
  forbidden_of_check (by decide +kernel)

/-- Nine black ticks, then a white tick with a white west cell. -/
theorem nine : Forbidden [.B, .B, .B, .B, .B, .B, .B, .B, .B, .a] :=
  forbidden_of_check (by decide +kernel)

/-- Beside an alternating stretch, five white ticks in a row with a black west cell. -/
theorem five_black_west : Forbidden [.b, .B, .b, .B, .b, .B, .b, .B, .b] :=
  forbidden_of_check (by decide +kernel)

/-- All 36 minimal forbidden windows of length at most 11, found by exhaustive search over centre
words without 00, west colours and east segments. A minimal window is forbidden while both of its
one-tick shortenings are not. -/
def table11 : List (List Sym) := [
  [.a, .B, .a], [.a, .B, .B, .B, .a], [.a, .B, .B, .b, .B, .a], [.a, .B, .B, .B, .B, .B, .a],
  [.a, .B, .B, .b, .B, .B, .b], [.a, .B, .B, .B, .B, .b, .B, .a], [.a, .B, .B, .b, .B, .B, .B, .a],
  [.a, .B, .B, .B, .B, .B, .B, .B, .a], [.a, .B, .B, .B, .B, .b, .B, .B, .b],
  [.a, .B, .B, .b, .B, .b, .B, .B, .a], [.b, .B, .b, .B, .B, .B, .b, .B, .a],
  [.b, .B, .b, .B, .B, .a, .B, .B, .b], [.b, .B, .b, .B, .b, .B, .b, .B, .b],
  [.B, .B, .B, .B, .B, .B, .B, .B, .B, .a], [.B, .B, .B, .B, .b, .B, .B, .b, .B, .a],
  [.B, .B, .B, .B, .b, .B, .a, .B, .B, .b], [.a, .B, .B, .B, .B, .B, .B, .b, .B, .a],
  [.a, .B, .B, .B, .B, .b, .B, .B, .B, .a], [.a, .B, .B, .b, .B, .B, .B, .B, .B, .a],
  [.a, .B, .B, .b, .B, .b, .B, .b, .B, .a], [.b, .B, .B, .b, .B, .a, .B, .b, .B, .a],
  [.b, .B, .a, .B, .B, .b, .B, .b, .B, .b], [.b, .B, .b, .B, .b, .B, .b, .B, .B, .a],
  [.B, .B, .B, .B, .B, .B, .B, .B, .b, .B, .a], [.B, .B, .B, .B, .B, .B, .B, .a, .B, .B, .b],
  [.a, .B, .B, .B, .B, .B, .B, .b, .B, .B, .b], [.a, .B, .B, .B, .B, .b, .B, .b, .B, .B, .a],
  [.a, .B, .B, .b, .B, .B, .B, .B, .b, .B, .a], [.a, .B, .B, .b, .B, .b, .B, .B, .B, .B, .a],
  [.a, .B, .B, .b, .B, .b, .B, .b, .B, .B, .b], [.a, .B, .b, .B, .B, .B, .a, .B, .b, .B, .a],
  [.a, .B, .b, .B, .B, .b, .B, .a, .B, .B, .a], [.a, .B, .b, .B, .a, .B, .b, .B, .b, .B, .a],
  [.b, .B, .b, .B, .B, .B, .B, .a, .B, .B, .a], [.b, .B, .b, .B, .B, .B, .b, .B, .B, .B, .a],
  [.b, .B, .b, .B, .B, .a, .B, .b, .B, .B, .a]]

theorem table11_check : table11.all check = true := by decide +kernel

theorem table11_forbidden : ∀ w ∈ table11, Forbidden w :=
  fun w hw => forbidden_of_check (List.all_eq_true.mp table11_check w hw)

/-- Each window of the table is minimal: dropping its first or its last tick leaves a window that
some east segment completes. -/
theorem table11_minimal :
    table11.all (fun w => !check w.dropLast && !check w.tail) = true := by decide +kernel

/-! ## Certificates from the west -/

def ssym (p : (Nat → Bool) × Bool) : Sym :=
  if p.2 = true then .B else if p.1 0 = true then .b else .a

/-- The shadow reads `w` from step `m` on. -/
def SReads (l : Nat → Bool) (c : Bool) (m : Nat) : List Sym → Prop
  | [] => True
  | y :: w => ssym (shadow l c m) = y ∧ SReads l c (m+1) w

instance (l : Nat → Bool) (c : Bool) : ∀ m w, Decidable (SReads l c m w)
  | _, [] => isTrue trivial
  | m, _y :: w =>
    have : Decidable (SReads l c (m+1) w) := instDecidableSReads l c (m+1) w
    inferInstanceAs (Decidable (_ ∧ _))

theorem ssym_left (x : History) (t : Nat) : ssym (left x t, x t 0) = symOf x t := by
  unfold ssym symOf left
  simp only [show (-1:Int) - ((0:Nat):Int) = -1 by omega]

theorem reads_of_sreads {x : History} (law : Law x) {s n : Nat} (q : Quiet x s n) :
    ∀ (w : List Sym) (m : Nat), m + w.length ≤ n → SReads (left x s) (x s 0) m w →
      Reads x (s+m) w := by
  intro w
  induction w with
  | nil => intro _ _ _; trivial
  | cons y w ih =>
    intro m hm r
    obtain ⟨hy, r⟩ := r
    refine ⟨?_, ?_⟩
    · rw [shadow_eq law q m (by simp at hm; omega), ssym_left] at hy
      exact hy
    · have := ih (m+1) (by simp at hm; omega) r
      rwa [show s+(m+1) = s+m+1 by omega] at this

/-- **A west certificate.** If the shadow of the left half-row and centre colour at tick `s`
reads a forbidden window ending `m + |w|` ticks later, the centre has an interruption into a
tick of `s+1, …, s+m+|w|`, whatever the right half. -/
theorem certificate {x : History} (law : Law x) {s m : Nat} {w : List Sym} (hw : Forbidden w)
    (hr : SReads (left x s) (x s 0) m w) : ¬ Quiet x s (m + w.length) := by
  intro q
  exact hw x law (s+m) (reads_of_sreads law q w m (Nat.le_refl _) hr) q.drop

/-- An example: sites -3, -2, -1 reading white, black, white beside a white centre force a
centre interruption within three ticks, whatever lies east. -/
theorem three_cells {x : History} (law : Law x) {s : Nat}
    (h3 : x s (-3) = false) (h2 : x s (-2) = true) (h1 : x s (-1) = false) (h0 : x s 0 = false) :
    ¬ Quiet x s 3 := by
  have hl : left x s 0 = false ∧ left x s 1 = true ∧ left x s 2 = false := by
    unfold left
    exact ⟨by rwa [show (-1:Int) - ((0:Nat):Int) = -1 by omega],
      by rwa [show (-1:Int) - ((1:Nat):Int) = -2 by omega],
      by rwa [show (-1:Int) - ((2:Nat):Int) = -3 by omega]⟩
  apply certificate law golden (m := 0)
  have key : ∀ l : Nat → Bool, l 0 = false → l 1 = true → l 2 = false →
      SReads l false 0 [.a, .B, .a] := by
    intro l a0 a1 a2
    refine ⟨?_, ?_, ?_, trivial⟩
    · simp [ssym, shadow, a0]
    · simp [ssym, shadow, cstep]
    · simp [ssym, shadow, cstep, lstep, a0, a1, a2, rule]
  rw [h0]
  exact key _ hl.1 hl.2.1 hl.2.2

/-! ## The exact criterion -/

theorem Quiet.cons {x : History} {s n : Nat} (h : ¬ (x s 0 = false ∧ x (s+1) 0 = false))
    (q : Quiet x (s+1) n) : Quiet x s (n+1) := by
  intro k hk
  cases k with
  | zero => simpa using h
  | succ k =>
    have := q k (by omega)
    rwa [show s+1+k = s+(k+1) by omega] at this

theorem not_quiet {x : History} {s n : Nat} (h : ¬ Quiet x s n) :
    ∃ k, k < n ∧ x (s+k) 0 = false ∧ x (s+k+1) 0 = false :=
  Classical.byContradiction fun hne => h fun k hk hp => hne ⟨k, hk, hp⟩

/-- The first `n` symbols the shadow reads from step `m` on. -/
def swin (l : Nat → Bool) (c : Bool) (m : Nat) : Nat → List Sym
  | 0 => []
  | n+1 => ssym (shadow l c m) :: swin l c (m+1) n

theorem swin_length (l : Nat → Bool) (c : Bool) : ∀ n m, (swin l c m n).length = n := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih => intro m; simp [swin, ih]

theorem sreads_swin (l : Nat → Bool) (c : Bool) : ∀ n m, SReads l c m (swin l c m n) := by
  intro n
  induction n with
  | zero => intro m; trivial
  | succ n ih => intro m; exact ⟨rfl, ih (m+1)⟩

/-- While the east meets the shadow's demands, the history follows the shadow and stays quiet. -/
theorem quiet_of_meets {x : History} (law : Law x) {l : Nat → Bool} {c : Bool} :
    ∀ (n m : Nat), shadow l c m = (left x m, x m 0) →
      meets (swin l c m n) (seg x m 0 n) = true → Quiet x m n := by
  intro n
  induction n with
  | zero => intro m _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro m hs hm
    have st := estep_seg law m n 0
    have e := centre_step law m
    have hd : (seg x m 0 (n+1)).head? = some (x m 1) := by simp [seg]
    have hw : swin l c m (n+1) = symOf x m :: swin l c (m+1) n := by
      show ssym (shadow l c m) :: _ = _
      rw [hs, ssym_left]
    rw [hw] at hm
    have key : ¬ (x m 0 = false ∧ x (m+1) 0 = false) ∧
        meets (swin l c (m+1) n) (seg x (m+1) 0 n) = true := by
      rw [← st]
      cases hy : symOf x m with
      | B =>
        have h0 := symOf_B hy
        rw [hy] at hm
        refine ⟨by simp [h0], ?_⟩
        rw [h0]
        exact hm
      | a =>
        obtain ⟨h0, hw0⟩ := symOf_a hy
        rw [hy] at hm
        simp only [meets, hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hm
        obtain ⟨hE, hm⟩ := hm
        refine ⟨?_, ?_⟩
        · rw [e, h0, hw0, hE]; simp [rule]
        · rw [h0]; exact hm
      | b =>
        obtain ⟨h0, hw0⟩ := symOf_b hy
        rw [hy] at hm
        simp only [meets, hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hm
        obtain ⟨hE, hm⟩ := hm
        refine ⟨?_, ?_⟩
        · rw [e, h0, hw0, hE]; simp [rule]
        · rw [h0]; exact hm
    have hs' : shadow l c (m+1) = (left x (m+1), x (m+1) 0) := by
      show (lstep (shadow l c m).1 (shadow l c m).2, cstep (shadow l c m).1 (shadow l c m).2) = _
      rw [hs]
      simp only
      rw [lstep_left law, cstep_left law m key.1]
    exact Quiet.cons key.1 (ih (m+1) hs' key.2)

/-- The row with left half-row `l`, centre `c` and the list `e` at sites 1, 2, …, white beyond. -/
def mkRow (l : Nat → Bool) (c : Bool) (e : List Bool) : Int → Bool := fun j =>
  if j < 0 then l (-1 - j).toNat else if j = 0 then c else e.getD (j - 1).toNat false

theorem seg_eq {x : History} {s : Nat} : ∀ (e : List Bool) (m : Int),
    (∀ i : Nat, i < e.length → x s (m + 1 + i) = e.getD i false) → seg x s m e.length = e := by
  intro e
  induction e with
  | nil => intro _ _; rfl
  | cons b e ih =>
    intro m h
    show x s (m+1) :: seg x s (m+1) e.length = b :: e
    have h0 : x s (m+1) = b := by simpa using h 0 (by simp)
    have h1 : ∀ i : Nat, i < e.length → x s (m + 1 + 1 + i) = e.getD i false := by
      intro i hi
      have := h (i+1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ, show m + 1 + ((i+1 : Nat) : Int) = m + 1 + 1 + (i : Int) by omega]
        at this
      exact this
    rw [h0, ih (m+1) h1]

theorem left_mkRow (l : Nat → Bool) (c : Bool) (e : List Bool) :
    left (evol (mkRow l c e)) 0 = l := by
  funext i
  show mkRow l c e (-1 - (i:Int)) = l i
  have h : (-1 - (i:Int)) < 0 := by omega
  simp only [mkRow, h, ↓reduceIte]
  rw [show (-1 - (-1 - (i:Int))) = (i:Int) by omega, Int.toNat_natCast]

theorem centre_mkRow (l : Nat → Bool) (c : Bool) (e : List Bool) :
    evol (mkRow l c e) 0 0 = c := by
  show mkRow l c e 0 = c
  simp [mkRow]

theorem seg_mkRow (l : Nat → Bool) (c : Bool) (e : List Bool) :
    seg (evol (mkRow l c e)) 0 0 e.length = e := by
  refine seg_eq e 0 (fun i _ => ?_)
  show mkRow l c e (0 + 1 + (i:Int)) = _
  have h1 : ¬ (0 + 1 + (i:Int)) < 0 := by omega
  have h2 : ¬ (0 + 1 + (i:Int)) = 0 := by omega
  simp only [mkRow, h1, h2, ↓reduceIte]
  rw [show (0 + 1 + (i:Int) - 1) = (i:Int) by omega, Int.toNat_natCast]

theorem length_of_mem_allLists : ∀ (n : Nat) (e : List Bool), e ∈ allLists n → e.length = n
  | 0, e, h => by
    simp only [allLists, List.mem_singleton] at h
    subst h
    rfl
  | n+1, e, h => by
    simp only [allLists, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> simp [length_of_mem_allLists n a ha]

theorem any_of_check_false {w : List Sym} (h : ¬ check w = true) :
    ∃ e, e ∈ allLists w.length ∧ meets w e = true := by
  apply List.any_eq_true.mp
  unfold check at h
  cases hb : (allLists w.length).any (meets w)
  · rw [hb] at h; exact absurd rfl h
  · rfl

/-- The left half-row `l` beside a centre of colour `c` forces a centre interruption into one of
the ticks `1, …, n`, whatever the right half. -/
def Forces (l : Nat → Bool) (c : Bool) (n : Nat) : Prop :=
  ∀ x : History, Law x → left x 0 = l → x 0 0 = c → ¬ Quiet x 0 n

/-- **The exact criterion.** The west forces an interruption within `n` ticks exactly when no
east segment of length `n` meets the demands of the shadow's first `n` symbols. -/
theorem forces_iff_check (l : Nat → Bool) (c : Bool) (n : Nat) :
    Forces l c n ↔ check (swin l c 0 n) = true := by
  constructor
  · intro hf
    apply Classical.byContradiction
    intro hc
    obtain ⟨e, he, hm⟩ := any_of_check_false hc
    have hlen : e.length = n := by rw [length_of_mem_allLists _ e he, swin_length]
    subst hlen
    apply hf (evol (mkRow l c e)) (law_evol _) (left_mkRow l c e) (centre_mkRow l c e)
    refine quiet_of_meets (l := l) (c := c) (law_evol _) e.length 0 ?_ ?_
    · show (l, c) = _
      rw [left_mkRow, centre_mkRow]
    · rw [seg_mkRow]
      exact hm
  · intro hc x law hl h0 q
    have r : SReads (left x 0) (x 0 0) 0 (swin l c 0 n) := by
      rw [hl, h0]
      exact sreads_swin l c n 0
    have := certificate law (forbidden_of_check hc) r
    rw [swin_length, Nat.zero_add] at this
    exact this q

/-- A white left half-row forces a centre interruption within nine ticks. -/
theorem white_left (c : Bool) : Forces (fun _ => false) c 9 := by
  rw [forces_iff_check]
  cases c <;> decide +kernel

/-! ## The window test is exact -/

def cbit : Sym → Bool
  | .B => true
  | _ => false

/-- No two white ticks in a row. -/
def valid : List Sym → Bool
  | y :: z :: w => (y == .B || z == .B) && valid (z :: w)
  | _ => true

theorem valid_tail {y : Sym} {w : List Sym} (h : valid (y :: w) = true) : valid w = true := by
  cases w with
  | nil => rfl
  | cons z w =>
    simp only [valid, Bool.and_eq_true] at h
    exact h.2

/-- The centre colours along `w`, then black. -/
def Colours (x : History) (s : Nat) : List Sym → Prop
  | [] => x s 0 = true
  | y :: w => x s 0 = cbit y ∧ Colours x (s+1) w

def colOf : List Sym → Nat → Bool
  | [], _ => true
  | y :: _, 0 => cbit y
  | _ :: w, n+1 => colOf w n

theorem colours_of_col {x : History} : ∀ (w : List Sym) (s : Nat),
    (∀ t, x (s+t) 0 = colOf w t) → Colours x s w
  | [], s, h => by show x s 0 = true; simpa [colOf] using h 0
  | _ :: w, s, h => ⟨by simpa [colOf] using h 0, colours_of_col w (s+1) (fun t => by
      have := h (t+1)
      rwa [show s+(t+1) = s+1+t by omega] at this)⟩

theorem next_black {x : History} {s : Nat} {y : Sym} {w : List Sym} (hy : y ≠ .B)
    (hv : valid (y :: w) = true) (hc : Colours x (s+1) w) : x (s+1) 0 = true := by
  cases w with
  | nil => exact hc
  | cons z w =>
    rw [hc.1]
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv.1 with h | h
    · exact absurd h hy
    · rw [h]; rfl

theorem reads_of_meets {x : History} (law : Law x) :
    ∀ (w : List Sym) (s : Nat), valid w = true → Colours x s w →
      meets w (seg x s 0 w.length) = true → Reads x s w ∧ Quiet x s w.length := by
  intro w
  induction w with
  | nil => intro s _ _ _; exact ⟨trivial, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | cons y w ih =>
    intro s hv hc hm
    have st := estep_seg law s w.length 0
    have e := centre_step law s
    have hd : (seg x s 0 (y :: w).length).head? = some (x s 1) := by simp [seg]
    obtain ⟨h0, hc⟩ := hc
    have finish : symOf x s = y → ¬ (x s 0 = false ∧ x (s+1) 0 = false) →
        meets w (seg x (s+1) 0 w.length) = true → Reads x s (y :: w) ∧ Quiet x s (w.length+1) :=
      fun hy hq hm' =>
        have r := ih (s+1) (valid_tail hv) hc hm'
        ⟨⟨hy, r.1⟩, Quiet.cons hq r.2⟩
    cases y with
    | B =>
      have h0 : x s 0 = true := h0
      refine finish (by simp [symOf, h0]) (by simp [h0]) ?_
      rw [← st, h0]
      exact hm
    | a =>
      have h0 : x s 0 = false := h0
      have h1 := next_black (by simp) hv hc
      simp only [meets, hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hm
      obtain ⟨hE, hm⟩ := hm
      have hW : x s (-1) = false := by
        rw [e, h0, hE] at h1
        revert h1
        cases x s (-1) <;> simp [rule]
      refine finish (by simp [symOf, h0, hW]) (by simp [h1]) ?_
      rw [← st, h0]
      exact hm
    | b =>
      have h0 : x s 0 = false := h0
      have h1 := next_black (by simp) hv hc
      simp only [meets, hd, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hm
      obtain ⟨hE, hm⟩ := hm
      have hW : x s (-1) = true := by
        rw [e, h0, hE] at h1
        revert h1
        cases x s (-1) <;> simp [rule]
      refine finish (by simp [symOf, h0, hW]) (by simp [h1]) ?_
      rw [← st, h0]
      exact hm

/-- **The window test is exact.** A window without two white ticks in a row is forbidden exactly
when no east segment of its length meets its demands. -/
theorem forbidden_iff_check {w : List Sym} (hv : valid w = true) :
    Forbidden w ↔ check w = true := by
  refine ⟨fun hf => ?_, forbidden_of_check⟩
  apply Classical.byContradiction
  intro hc
  obtain ⟨e, he, hm⟩ := any_of_check_false hc
  have hlen : e.length = w.length := length_of_mem_allLists _ e he
  let R : Int → Bool := fun p => e.getD (p - 1).toNat false
  have law : Law (evol (conf R (colOf w))) := law_evol _
  have hseg : seg (evol (conf R (colOf w))) 0 0 w.length = e := by
    rw [← hlen]
    refine seg_eq e 0 (fun i _ => ?_)
    rw [show evol (conf R (colOf w)) 0 (0 + 1 + (i:Int)) = R (0 + 1 + (i:Int)) from
      (realize R (colOf w)).1 _ (by omega)]
    show e.getD (0 + 1 + (i:Int) - 1).toNat false = _
    rw [show (0 + 1 + (i:Int) - 1) = (i:Int) by omega, Int.toNat_natCast]
  have hcol := colours_of_col (x := evol (conf R (colOf w))) w 0 (fun t => by
    rw [Nat.zero_add]
    exact (realize R (colOf w)).2 t)
  have r := reads_of_meets law w 0 hv hcol (by rw [hseg]; exact hm)
  exact hf _ law 0 r.1 r.2

/-! ## The east alone forces nothing -/

/-- **No east certificate.** Every right half is part of a history whose centre follows any
prescribed column, so it can avoid interruptions for ever. -/
theorem east_cannot_force (R : Int → Bool) (c : Nat → Bool) :
    ∃ x : History, Law x ∧ (∀ p : Int, 1 ≤ p → x 0 p = R p) ∧ ∀ t, x t 0 = c t :=
  ⟨evol (conf R c), law_evol _, (realize R c).1, (realize R c).2⟩

theorem east_quiet (R : Int → Bool) :
    ∃ x : History, Law x ∧ (∀ p : Int, 1 ≤ p → x 0 p = R p) ∧ ∀ s n, Quiet x s n := by
  obtain ⟨x, law, hR, hc⟩ := east_cannot_force R (fun t => t % 2 == 0)
  refine ⟨x, law, hR, fun s n k _ h => ?_⟩
  rw [hc, hc] at h
  obtain ⟨a, b⟩ := h
  simp only [beq_eq_false_iff_ne] at a b
  omega

/-! ## The open statement QW and the single seed -/

/-- The row is white far to the left. -/
def LeftFinite (r : Int → Bool) : Prop := ∃ M : Int, ∀ j, j < M → r j = false

/-- **QW (open).** Every Rule 30 history whose initial row is white far to the left has a
centre interruption. -/
def QW : Prop :=
  ∀ x : History, Law x → LeftFinite (x 0) → ∃ t, x t 0 = false ∧ x (t+1) 0 = false

theorem leftFinite_step {x : History} (law : Law x) :
    ∀ t, LeftFinite (x 0) → LeftFinite (x t) := by
  intro t
  induction t with
  | zero => exact id
  | succ t ih =>
    intro h
    obtain ⟨M, hM⟩ := ih h
    refine ⟨M - 1, fun j hj => ?_⟩
    rw [law t j, hM (j-1) (by omega), hM j (by omega), hM (j+1) (by omega)]
    rfl

/-- Under QW every history with a finite left half has centre interruptions at arbitrarily
late ticks. -/
theorem late_of_QW (hq : QW) {x : History} (law : Law x) (hx : LeftFinite (x 0)) (T : Nat) :
    ∃ t, T ≤ t ∧ x t 0 = false ∧ x (t+1) 0 = false := by
  let y : History := fun t j => x (T+t) j
  have ly : Law y := fun t j => by
    show x (T+(t+1)) j = _
    rw [show T+(t+1) = T+t+1 by omega]
    exact law (T+t) j
  obtain ⟨t, a, b⟩ := hq y ly (leftFinite_step law T hx)
  exact ⟨T+t, by omega, a, by rw [show T+t+1 = T+(t+1) by omega]; exact b⟩

/-- Centre interruptions at arbitrarily late ticks. -/
def Late : Prop := ∀ T, ∃ t, T ≤ t ∧ center t = false ∧ center (t+1) = false

/-- Under QW the single seed selects its centre at arbitrarily late ticks. -/
theorem seed_of_QW (hq : QW) : Late :=
  fun T => late_of_QW hq law_seed ⟨0, fun j hj => by simp [cell]; omega⟩ T

/-- Centre interruptions at arbitrarily late ticks leave the centre with no quiet tail, and in
particular with no eventual period 2. -/
theorem no_quiet_tail_of_late (h : Late) :
    ¬ ∃ T, ∀ n, Quiet cell T n := by
  rintro ⟨T, hT⟩
  obtain ⟨t, ht, a, b⟩ := h T
  exact hT (t - T + 1) (t - T) (by omega) (by rw [show T + (t-T) = t by omega]; exact ⟨a, b⟩)

theorem no_period_two_of_late (h : Late) :
    ¬ ∃ T, ∀ t, T ≤ t → center (t+2) = center t := by
  rintro ⟨T, hT⟩
  obtain ⟨t, ht, a, b⟩ := h T
  have all : ∀ k, center (t+k) = false ∧ center (t+k+1) = false := by
    intro k
    induction k with
    | zero => exact ⟨a, b⟩
    | succ k ih =>
      refine ⟨by rw [show t+(k+1) = t+k+1 by omega]; exact ih.2, ?_⟩
      rw [show t+(k+1)+1 = (t+k)+2 by omega, hT (t+k) (by omega)]
      exact ih.1
  exact center_not_eventually_constant ⟨t, false, fun u hu => by
    obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, by omega⟩
    exact (all k).1⟩

/-- QW excludes an eventual period 2 of the centre, for every transient. -/
theorem no_period_two_of_QW (hq : QW) : ¬ ∃ T, ∀ t, T ≤ t → center (t+2) = center t :=
  no_period_two_of_late (seed_of_QW hq)

/-- **The seed's own criterion.** If the seed's left half-row and centre force an interruption at
every tick, the seed has centre interruptions at arbitrarily late ticks. Each instance is the
finite test `forces_iff_check`. -/
theorem seed_late_of_forces (h : ∀ T, ∃ n, Forces (left cell T) (cell T 0) n) : Late := by
  intro T
  obtain ⟨n, hn⟩ := h T
  let y : History := fun t j => cell (T+t) j
  have ly : Law y := fun t j => by
    show cell (T+(t+1)) j = _
    rw [show T+(t+1) = T+t+1 by omega]
    exact law_seed (T+t) j
  obtain ⟨k, _, a, b⟩ := not_quiet (hn y ly rfl rfl)
  exact ⟨T+k, by omega, by simpa [y, center] using a,
    by rw [show T+k+1 = T+(k+1) by omega]; simpa [y, center] using b⟩

/-- A finite left half-row. -/
def FiniteLeft (l : Nat → Bool) : Prop := ∃ N, ∀ i, N ≤ i → l i = false

/-- **QWu (open).** Every finite left half-row, beside either centre colour, forces a centre
interruption within some number of ticks. -/
def QWu : Prop := ∀ l c, FiniteLeft l → ∃ n, Forces l c n

theorem QWu_iff_check : QWu ↔ ∀ l c, FiniteLeft l → ∃ n, check (swin l c 0 n) = true :=
  ⟨fun h l c hl => (h l c hl).elim fun n hn => ⟨n, (forces_iff_check l c n).mp hn⟩,
   fun h l c hl => (h l c hl).elim fun n hn => ⟨n, (forces_iff_check l c n).mpr hn⟩⟩

theorem QW_of_QWu (h : QWu) : QW := by
  intro x law hx
  obtain ⟨M, hM⟩ := hx
  obtain ⟨n, hn⟩ := h (left x 0) (x 0 0) ⟨(-M).toNat, fun i hi => hM _ (by omega)⟩
  obtain ⟨k, _, a, b⟩ := not_quiet (hn x law rfl rfl)
  exact ⟨k, by simpa using a, by simpa using b⟩

/-- QW follows from certificates for left halves alone: the shadow of every finite left half-row,
with either centre colour, reads a forbidden window. -/
theorem QW_of_shadow
    (h : ∀ (l : Nat → Bool) (c : Bool), FiniteLeft l → ∃ m w, Forbidden w ∧ SReads l c m w) :
    QW := by
  apply QW_of_QWu
  intro l c hl
  obtain ⟨m, w, hw, hr⟩ := h l c hl
  exact ⟨m + w.length, fun x law hx h0 => by
    rw [← hx, ← h0] at hr
    exact certificate law hw hr⟩

end Ruliology.CellularAutomata.Rule30EventWords.West

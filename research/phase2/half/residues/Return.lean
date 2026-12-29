module
public import Ruliology.CellularAutomata.Rule30Prize

/-! Rigidity of a two-tick return. Physical coordinates increase to the west.
    If wall is true, depth one is i = 0 and sites i < 0 are held white.
    Births and white-to-white events must be exact. Survivors must be isolated.
    Only the middle row may differ from the true two-tick history. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Return
open Rule30Jen

abbrev Row := Int → Bool

def step (wall : Bool) (X : Row) (j : Int) : Bool :=
  if wall = true ∧ j < 0 then false else rule (X (j+1)) (X j) (X (j-1))

def sep (x y u v : Bool) : Prop :=
  ¬ (x = true ∧ y = true ∧ u = true ∧ v = true)

instance (x y u v : Bool) : Decidable (sep x y u v) := by unfold sep; infer_instance

def valid (wall : Bool) (X U : Row) : Prop :=
  (∀ i, X i = false → U i = step wall X i) ∧
  (∀ i, sep (X i) (X (i+1)) (U i) (U (i+1)))

def gain (real claim : Bool) : Nat := if real = false ∧ claim = true then 1 else 0

-- The two errors at slot j refer to sites j on tick one and j-1 on tick two.
def plus (wall : Bool) (X U : Row) (j : Int) : Nat :=
  gain (step wall X j) (U j) +
  gain (step wall U (j-1)) (step wall (step wall X) (j-1))

def minus (wall : Bool) (X U : Row) (j : Int) : Nat :=
  gain (U j) (step wall X j) +
  gain (step wall (step wall X) (j-1)) (step wall U (j-1))

-- The eastern neighbour of the second-step site is treated as a free bit.
-- This covers the second slot from a clamped wall too.
theorem table : ∀ a b c d e f r s t u : Bool,
    let B := rule c b a
    let C := rule d c b
    let D := rule e d c
    let z := rule C B f
    let w := rule D C B
    (b = false → s = B) → (c = false → t = C) →
    sep b c s t → sep c d t u →
    (s = false → z = rule t s r) → sep s t z w →
    gain C t + gain (rule t s r) z ≤ gain u D + gain w (rule u t s) := by
  decide +kernel

theorem first : ∀ c d e t u : Bool,
    let C := rule d c false
    let D := rule e d c
    (c = false → t = C) → sep c d t u →
    gain C t ≤ gain u D + gain (rule D C false) (rule u t false) := by
  decide +kernel

theorem inject (wall : Bool) (X U : Row)
    (hx : ∀ j, wall = true → j < 0 → X j = false)
    (h : valid wall X U) (k : valid wall U (step wall (step wall X))) (j : Int) :
    plus wall X U j ≤ minus wall X U (j+1) := by
  have hu (i : Int) (a : wall = true) (b : i < 0) : U i = false := by
    rw [h.1 _ (hx _ a b)]
    simp [step, a, b]
  unfold plus minus
  rw [Int.add_sub_cancel]
  by_cases a : wall = true ∧ j < 0
  · have b : j-1 < 0 := by omega
    simp [gain, step, a.1, a.2, b, hu j a.1 a.2]
  by_cases b : wall = true ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := b
    have he := hx (-1) rfl (by decide)
    have hf := hu (-1) rfl (by decide)
    have hz := h.1 0
    simp [step, he] at hz
    simpa [step, he, hf, gain] using first (X 0) (X 1) (X 2) (U 0) (U 1) hz (h.2 0)
  have j1 : ¬(wall = true ∧ j-1 < 0) := by
    intro hh
    exact a ⟨hh.1, by have ne : j ≠ 0 := fun e => b ⟨hh.1,e⟩; omega⟩
  have j2 : ¬(wall = true ∧ j+1 < 0) := by
    intro hh
    exact a ⟨hh.1, by omega⟩
  have prev : j-1+1=j := by omega
  have a1 := h.1 (j-1)
  have a2 := h.1 j
  have a3 := h.2 (j-1)
  have a4 := k.1 (j-1)
  have a5 := k.2 (j-1)
  have at' (V : Row) (l : Int) (ok : ¬ (wall = true ∧ l < 0)) :
      step wall V l = rule (V (l+1)) (V l) (V (l-1)) := by unfold step; simp only [ite_eq_right ok]
  simp only [at' _ _ j1, at' _ _ a, at' _ _ j2, prev, Int.add_sub_cancel] at a1 a2 a3 a4 a5 ⊢
  exact table _ _ _ _ _ _ _ _ _ _ a1 a2 a3 (h.2 j) a4 a5

def total (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total p n + p n

def weight (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weight p n + (n+1)*p n

theorem charge (p q : Nat → Nat) (h : ∀ i, p i ≤ q (i+1)) (n : Nat) :
    weight p n + total p n ≤ weight q (n+1) := by
  induction n with
  | zero => simp [total, weight]
  | succ n ih =>
    have aux := Nat.mul_le_mul_left (n+1+1) (h n)
    rw [Nat.add_mul, Nat.one_mul] at aux
    rw [weight, total, weight]
    omega

theorem wzero (p : Nat → Nat) (n : Nat) (h : total p n = 0) : weight p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total] at h
    rw [weight, ih (by omega), show p n = 0 by omega, Nat.mul_zero]

theorem each (p : Nat → Nat) (n : Nat) (h : weight p n = 0) :
    ∀ i, i < n → p i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [weight] at h
    intro i hi
    by_cases he : i = n
    · subst i
      have ht : (n+1)*p n = 0 := by omega
      exact (Nat.mul_eq_zero.mp ht).resolve_left (by omega)
    exact ih (by omega) i (by omega)

theorem balanced (p q : Nat → Nat) (h : ∀ i, p i ≤ q (i+1)) (n : Nat)
    (endq : q n = 0) (eq : weight p n = weight q n) :
    ∀ i, i < n → p i = 0 ∧ q i = 0 := by
  have hc := charge p q h n
  rw [weight, endq, Nat.mul_zero] at hc
  have hp : total p n = 0 := by omega
  have hz := wzero p n hp
  exact fun i hi => ⟨each p n hz i hi, each q n (eq ▸ hz) i hi⟩

theorem same (a b : Bool) (h : gain a b = 0) (k : gain b a = 0) : a = b := by
  cases a <;> cases b <;> simp_all [gain]

theorem rigidity (wall : Bool) (X U : Row)
    (hx : ∀ j, wall = true → j < 0 → X j = false)
    (h : valid wall X U) (k : valid wall U (step wall (step wall X)))
    (start : Int) (n : Nat)
    (endq : minus wall X U (start+n) = 0)
    (eq : weight (fun i => plus wall X U (start+i)) n =
          weight (fun i => minus wall X U (start+i)) n) :
    ∀ i : Nat, i < n → U (start+i) = step wall X (start+i) := by
  have ht (i : Nat) : plus wall X U (start+i) ≤ minus wall X U (start+↑(i+1)) := by
    simpa [Int.add_assoc] using inject wall X U hx h k (start+i)
  intro i hi
  obtain ⟨a,b⟩ := balanced (fun i => plus wall X U (start+i))
    (fun i => minus wall X U (start+i)) ht n endq eq i hi
  simp only [plus, minus] at a b
  exact same _ _ (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30Return

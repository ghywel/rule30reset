import Composition

/-!
New correction bits in the R162 decomposition. The state stores the future
adjacent products of previously launched waves. This is a specification,
not the finite-depth binomial algorithm. All positions are physical sites.
-/
namespace FlipComposition.Sources
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev History := Nat → Row

/-- Total damage when y is the edited copy. -/
def total (x y : Row) (t : Nat) := plus (evol y t) (evol x t)

/-- A new bit is the total adjacent product minus the within-wave products. -/
def output (x y : Row) (past : History) (t : Nat) : Row :=
  plus (adjacent (total x y t)) (past t)

/-- The adjacent products at t from one wave for each site of row b at s.
For t ≥ s only j ∈ [i-(t-s), i+(t-s)] can reach i. -/
def batch (x b : Row) (s t : Nat) (i : Int) : Bool :=
  let n := t-s
  let atSite := fun (k : Nat) =>
    let j := i - (n:Int) + (k:Int)
    b j && adjacent (dmg (evol x s) j n) i
  ((List.range (2*n+1)).map atSite).foldr xor false

/-- past x y p n stores within-wave products from the initial list (p)
and new sources at ticks 1..n, used only at observation times t ≥ n. -/
def past (x y : Row) (p : History) : Nat → History
  | 0 => p
  | n+1 =>
    let q := past x y p n
    fun t => plus (q t) (batch x (output x y q n) (n+1) t)

/-- Parent time n. The emitted correction belongs to tick n+1. -/
def born (x y : Row) (p : History) (n : Nat) :=
  output x y (past x y p n) n

def single (x : Row) (a : Int) (t : Nat) := adjacent (dmg x a t)

def addSingle (x : Row) (p : History) (a : Int) : History :=
  fun t => plus (single x a t) (p t)

private theorem batch_equal (x b c : Row) (s t : Nat) (a i : Int)
    (st : s ≤ t) (hi : a + t ≤ i)
    (same : ∀ j : Int, a + s ≤ j → b j = c j) :
    batch x b s t i = batch x c s t i := by
  unfold batch
  dsimp only
  congr 1
  apply List.map_congr_left
  intro k _
  rw [same _ (by omega)]

private theorem single_off (x : Row) (a : Int) (t : Nat) (i : Int) (hi : a+t ≤ i) :
    single x a t i = false := by
  simp only [single, adjacent, (edge x a t).2 (i+1) (by omega), Bool.and_false]

private theorem toggle (x y : Row) (a : Int) (t : Nat) (i : Int) :
    total x (flip y a) t i = xor (total x y t i) (dmg y a t i) := by
  simp only [total, plus, dmg]
  cases evol (flip y a) t i <;> cases evol y t i <;> cases evol x t i <;> rfl

/-- Strictly east of a+t the outputs agree when we append one extra flip at a. -/
private theorem output_off (x y : Row) (p q : History) (a : Int) (t : Nat)
    (i : Int) (hi : a+t < i) (same : q t i = p t i) :
    output x (flip y a) q t i = output x y p t i := by
  simp only [output, plus, adjacent, toggle, same, (edge y a t).2 i hi,
    (edge y a t).2 (i+1) (by omega), Bool.xor_false]

/-- Earlier corrections affected by this flip are too far west to
contribute an internal product at or to the right of its leading tip. -/
theorem past_equal (x y : Row) (p : History) (a : Int) (n : Nat) :
    ∀ t : Nat, n ≤ t → ∀ i : Int, a+t ≤ i →
    past x (flip y a) (addSingle x p a) n t i = past x y p n t i := by
  induction n with
  | zero =>
    intro t _ i hi
    simp only [past, addSingle, plus, single_off x a t i hi, Bool.false_xor]
  | succ n ih =>
    intro t ht i hi
    simp only [past, plus]
    rw [ih t (by omega) i hi]
    congr 1
    apply batch_equal _ _ _ _ _ a _ ht hi
    intro j hj
    exact output_off x y _ _ a n j (by omega) (ih n (by omega) j (by omega))

/-- Toggling one more initial bit reads out the full damage just beyond
its eastern edge, by comparing two new births one tick later. -/
theorem leading (x y : Row) (p : History) (a : Int) (t : Nat) :
    xor (born x (flip y a) (addSingle x p a) t (a+t)) (born x y p t (a+t)) =
    total x y t (a+t+1) := by
  simp only [born, output, plus, adjacent, past_equal x y p a t t (by omega) (a+t) (by omega),
    toggle, (edge y a t).1, (edge y a t).2 (a+t+1) (by omega)]
  cases total x y t (a+t) <;> cases total x y t (a+t+1) <;>
    cases past x y p t t (a+t) <;> rfl

private theorem batch_zero (x : Row) (s t : Nat) (i : Int) :
    batch x (fun _ => false) s t i = false := by
  unfold batch
  dsimp only
  generalize List.range _ = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    rfl

private theorem solitary (x : Row) (b : Int) (t : Nat) :
    output x (flip x b) (single x b) t = fun _ => false := by
  funext i
  change xor (single x b t i) (single x b t i) = false
  cases single x b t i <;> rfl

theorem no_single_birth (x : Row) (b : Int) (t : Nat) :
    born x (flip x b) (single x b) t = fun _ => false := by
  have fixed : past x (flip x b) (single x b) t = single x b := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext r i
      simp only [past, ih, solitary, plus, batch_zero, Bool.xor_false]
  rw [born, fixed, solitary]

def pair (x : Row) (a b : Int) :=
  born x (flip (flip x b) a) (addSingle x (single x b) a)

theorem pair_edge (x : Row) (a b : Int) (t : Nat) :
    pair x a b t (a+t) = dmg x b t (a+t+1) := by
  have h := leading x (flip x b) (single x b) a t
  rw [no_single_birth, Bool.xor_false] at h
  exact h

theorem natural_edge (t : Nat) : pair start (-1) 1 t ((t:Int)-1) = odd t := by
  rw [show (t:Int)-1 = -1+(t:Int) by omega, pair_edge,
      show -1+(t:Int)+1 = t by omega]
  exact (stripe t).1

private theorem erased (t : Nat) (i : Int) : evol (flip start 0) t i = false := by
  induction t generalizing i with
  | zero => simp [flip, start, evol]
  | succ t ih => simp [evol, ih, rule]

private theorem seed (t : Nat) : ∀ i, evol start t i = cell t i := by
  induction t with
  | zero => intro i; rfl
  | succ t ih => intro i; simp only [evol,cell,ih]

theorem seed_read (a : Int) (t : Nat) :
    pair start a 0 t (a+t) = cell t (a+t+1) := by
  rw [pair_edge]
  simp only [dmg, plus, erased, Bool.false_xor, seed]

/-- Varying the separation by the requested time reads the named centre bit. -/
theorem centre (t : Nat) :
    pair start (-((t:Int)+1)) 0 t (-1) = cell t 0 := by
  simpa only [show -((t:Int)+1)+t = -1 by omega, show (-1:Int)+1=0 by decide]
    using seed_read (-((t:Int)+1)) t

private theorem shift (b : Int) (t : Nat) (i : Int) :
    evol (flip start (-b)) t (i-b) = evol (flip start b) t i := by
  induction t generalizing i with
  | zero =>
    simp only [evol, flip, start, show (i-b=0) ↔ i=b by omega, show (i-b= -b) ↔ i=0 by omega]
    cases decide (i=0) <;> cases decide (i=b) <;> rfl
  | succ t ih =>
    simp only [evol, show i-b-1=i-1-b by omega, show i-b+1=i+1-b by omega, ih]

private theorem outside (t : Nat) (i : Int) (h : i < -(t:Int)) :
    evol start t i = false := by
  induction t generalizing i with
  | zero => simp [start, evol, show i ≠ 0 by omega]
  | succ t ih =>
    simp [evol, rule, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]

/-- Both experiments retain the seed and add two black sites. -/
theorem centre_keep (t : Nat) (b : Int) (hb : b=(t:Int)+1) :
    xor (pair start (-b) b t (-1)) (pair start (-2*b) (-b) t (-b-1)) = cell t 0 := by
  have left := pair_edge start (-b) b t
  have right := pair_edge start (-2*b) (-b) t
  rw [show -b+(t:Int) = -1 by omega, show (-1:Int)+1=0 by decide] at left
  rw [show -2*b+(t:Int) = -b-1 by omega, show -b-1+1=0-b by omega] at right
  simp only [left, right, dmg, plus, outside t (0-b) (by omega), shift]
  rw [seed t 0]
  cases evol (flip start b) t 0 <;> cases cell t 0 <;> rfl

end FlipComposition.Sources

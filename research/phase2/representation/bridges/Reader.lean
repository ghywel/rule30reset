import Guard
import Ruliology.CellularAutomata.Rule30DrivenLogWindow
import Ruliology.CellularAutomata.Rule30Prize

/-! A one-sided, one-bin uncertainty in a normalized six-bit reading.
The same input drives two one-bit state machines. A carry can never
force a toggle immediately followed by another unresolved input. -/
namespace PhaseTwo.Reader
open PhaseTwo.Signed Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30DrivenWindow Rule30DrivenWindow.Carpet Rule30DrivenLogWindow

inductive Cmd where
  | forceBit (b : Bool)
  | keep
  | toggle
deriving DecidableEq, Repr
open Cmd

def run : Cmd → Bool → Bool
  | forceBit b, _ => b
  | keep, b => b
  | toggle, b => !b

def hard : Cmd → Prop
  | forceBit _ => True
  | _ => False

instance (r : Cmd) : Decidable (hard r) := by cases r <;> unfold hard <;> infer_instance

def first (q : Int) : Cmd :=
  if q = 31 then toggle else if q = 63 then keep else forceBit (decide (32 ≤ q))

def second (q : Int) : Cmd :=
  if q%32 = 15 then toggle else if q%32 = 31 then keep else forceBit (decide (q%32 < 16))

def pack (x a b c d e : Bool) : Int :=
  32*bit x + 16*bit (!a) + 8*bit b + 4*bit (!c) + 2*bit d + bit (!e)

def value (t : Nat) := pack (cell t 0) (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5)
def Fits (q : Nat → Int) : Prop :=
  ∀ t, 5 ≤ t → q t = value t ∨ q t = (value t + 63)%64

/-- Change the sign convention at odd times to put physical columns in fixed places. -/
def normalize (odd : Bool) (r : Int) := if odd then (30-r)%64 else r%64

private theorem norm_arith (s x a b c d e : Bool) (z : Int) :
    let v := 32*((1-2*bit (!s))*bit x+2*z)+Guard.code s e d c b a
    (normalize (!s) v = pack x a b c d e ∨ normalize (!s) v = (pack x a b c d e+63)%64) ∧
    (normalize (!s) (v-1) = pack x a b c d e ∨
    normalize (!s) (v-1) = (pack x a b c d e+63)%64) := by
  have B := fun y => show 0 ≤ bit y ∧ bit y ≤ 1 ∧ bit (!y) = 1-bit y by
    cases y <;> decide
  have := B x
  have := B a
  have := B b
  have := B c
  have := B d
  have := B e
  have mod_eq (u v t : Int) (h : u = v+64*t) : u%64 = v%64 := by
    rw [h, Int.add_mul_emod_self_left]
  have rng : pack x a b c d e%64 = pack x a b c d e := by
    apply Int.emod_eq_of_lt <;> unfold pack <;> omega
  cases s <;> simp [normalize, Guard.code, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, show bit true = 1 by rfl, show bit false = 0 by rfl]
  · constructor
    · right; apply mod_eq _ _ (-z-1); unfold pack; omega
    · left; rw [←rng]; apply mod_eq _ _ (-z); unfold pack; omega
  · constructor
    · left; rw [←rng]; apply mod_eq _ _ z; unfold pack; omega
    · right; apply mod_eq _ _ (z-1); unfold pack; omega

/-- Applies to an arbitrary lower estimate of the shifted row, including
the independently rounded bands. No assumption on how that estimate was made. -/
theorem fits_lower (lo : Nat → Int)
    (bound : ∀ m : Nat, let v := 3^(m+5)-2*corrections 0 (m+5)-Guard.minimum (m+5)
                       lo (m+5) ≤ v ∧ v < lo (m+5)+2^m) :
    Fits (fun t => normalize (Guard.neg t) (lo t / 2^(t-5))) := by
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m+5 := ⟨t-5,by omega⟩
  let a := row (m+5)
  obtain ⟨z, hz⟩ := prefix_whole (m+5) (m+5+1)
  have hx := Guard.top5 a m
  change PhaseTwo.Signed.read a (m+5) - Guard.minimum (m+5) = _ at hx
  rw [PhaseTwo.Signed.read, Guard.signed_power] at hz
  have hm : (2:Int)^(m+5) = 2^m*32 := by rw [Int.pow_add]; rfl
  rw [hm] at hz
  let k := (1-2*bit (Guard.neg (m+5))) * bit (a (m+5)) + 2*z
  let v := 32*k + Guard.code (Guard.neg m) (a m) (a (m+1)) (a (m+2)) (a (m+3)) (a (m+4))
  have id : X (m+5) - Guard.minimum (m+5) = 2^m*v + Guard.residue a m := by
    unfold v k a
    grind
  have h := bound m
  have j := jump 0 (m+5)
  rw [Nat.zero_add, show X 0 = 1 by rfl, Int.mul_one] at j
  obtain ⟨u,w⟩ := Guard.in_range a m
  have lohi : lo (m+5) / 2^m = v ∨ lo (m+5) / 2^m = v-1 := by
    have hp : (0:Int) < 2^m := by omega
    have top : lo (m+5) / 2^m < v+1 := by
      rw [Int.ediv_lt_iff_lt_mul hp, Int.mul_comm,Int.mul_add,Int.mul_one]
      omega
    have bot : v-1 ≤ lo (m+5) / 2^m := by
      rw [Int.le_ediv_iff_mul_le hp, Int.mul_comm,Int.mul_sub,Int.mul_one]
      omega
    omega
  have ng : Guard.neg (m+5) = !Guard.neg m := by simp [Guard.neg]
  have val : value (m+5) = pack (a (m+5)) (a (m+4)) (a (m+3)) (a (m+2)) (a (m+1)) (a m) := by
    simp [value, a, row, Rule30Diagonals.R]
    congr 2 <;> omega
  have nr := norm_arith (Guard.neg m) (a (m+5)) (a (m+4)) (a (m+3)) (a (m+2)) (a (m+1)) (a m) z
  dsimp only
  rw [Nat.add_sub_cancel, ng, val]
  rcases lohi with l|l
  · rw [l]; unfold v k; rw [ng]; exact nr.1
  · rw [l]; unfold v k; rw [ng]; exact nr.2

/-! Local rule. Two alternating child cells already suffice to prevent
a toggle followed by another ambiguity, once the previous input decoded a toggle. -/
def Good (x a b c before : Bool) (r : Cmd) : Prop :=
  x = run r before ∧ (¬hard r → a ≠ b) ∧
    (r = toggle → rule x a b = rule a b c)

instance (x a b c before : Bool) (r : Cmd) : Decidable (Good x a b c before r) := by
  unfold Good
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem gate : ∀ w x a b c d e f : Bool,
    let y := rule w x a
    let u := rule x a b
    let v := rule a b c
    let i := rule b c d
    let j := rule c d e
    let l := rule d e f
    let r := pack y u v i j l
    Good y u v i x (first r) ∧ Good u v i j a (second r) ∧
    Good y u v i x (first ((r+63)%64)) ∧ Good u v i j a (second ((r+63)%64)) := by
  decide +kernel

theorem local_read {q : Nat → Int} (ok : Fits q) (t : Nat) (ht : 4 ≤ t) :
    Good (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2) (cell (t+1) 3) (cell t 0) (first (q (t+1))) ∧
    Good (cell (t+1) 1) (cell (t+1) 2) (cell (t+1) 3) (cell (t+1) 4) (cell t 1) (second (q (t+1))) := by
  have h := gate (cell t (-1)) (cell t 0) (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6)
  rcases ok (t+1) (by omega) with l|l
  · rw [l]; exact ⟨h.1,h.2.1⟩
  · rw [l]; exact h.2.2

structure Follows (r : Nat → Cmd) (x : Nat → Bool) : Prop where
  step : ∀ t, 5 ≤ t → x t = run (r t) (x (t-1))
  after : ∀ t, 5 ≤ t → r t = toggle → hard (r (t+1))

theorem follows {q : Nat → Int} (ok : Fits q) :
    Follows (first ∘ q) center ∧ Follows (second ∘ q) (fun t => cell t 1) := by
  constructor
  · constructor
    · rintro (_|t) ht
      · omega
      · exact (local_read ok t (by omega)).1.1
    · rintro (_|t) ht r
      · omega
      · apply Classical.byContradiction
        intro hn
        exact (local_read ok (t+1) (by omega)).1.2.1 hn
          ((local_read ok t (by omega)).1.2.2 r)
  · constructor
    · rintro (_|t) ht
      · omega
      · exact (local_read ok t (by omega)).2.1
    · rintro (_|t) ht r
      · omega
      · apply Classical.byContradiction
        intro hn
        exact (local_read ok (t+1) (by omega)).2.2.1 hn
          ((local_read ok t (by omega)).2.2.2 r)

variable {r : Nat → Cmd} {x : Nat → Bool}

theorem Follows.unresolved (h : Follows r x) {t : Nat} (ht : 5 ≤ t)
    (u : ¬hard (r t)) (v : ¬hard (r (t+1))) : r t = keep := by
  cases eq : r t with
  | keep => rfl
  | forceBit b => exact (u (eq ▸ (show hard (forceBit b) from trivial))).elim
  | toggle => exact (v (h.after t ht eq)).elim

/-- A disagreement under a repeated instruction propagates backwards. -/
theorem Follows.back (h : Follows r x) {t p : Nat} (ht : 5 ≤ t)
    (eq : r (t+p) = r t) (diff : x (t+p) ≠ x t) :
    ¬hard (r (t+p)) ∧ x (t-1+p) ≠ x (t-1) := by
  rw [h.step (t+p) (by omega), h.step t ht, eq, show t+p-1 = t-1+p by omega] at diff
  rw [eq]
  constructor
  · cases e : r t with
    | forceBit b => rw [e] at diff; exact (diff rfl).elim
    | _ => exact id
  · intro ht'; rw [ht'] at diff; exact diff rfl

/-- A full period of overlapping comparisons recovers the actual colour.
In particular the transfer does not double the lag. -/
theorem Follows.lag (h : Follows r x) {t p : Nat} (hp : 0 < p) (ht : p+4 ≤ t)
    (eq : ∀ j, t < j+p → j ≤ t → r (j+p) = r j) : x (t+p) = x t := by
  apply Classical.byContradiction
  intro diff
  have prev : ∀ i, i ≤ p → x (t-i+p) ≠ x (t-i) := by
    intro i hi
    induction i with
    | zero => exact diff
    | succ i ih =>
      rw [← Nat.sub_sub]
      exact (h.back (t:=t-i) (p:=p) (by omega) (eq _ (by omega) (by omega)) (ih (by omega))).2
  have unresolved : ∀ j, t < j → j ≤ t+p → ¬hard (r j) := by
    intro j lj uj
    let i := t+p-j
    have hji : t-i+p = j := by dsimp [i]; omega
    rw [← hji]
    exact (h.back (t:=t-i) (p:=p) (by omega) (eq _ (by omega) (by omega)) (prev i (by omega))).1
  have atT : ¬hard (r t) := by
    rw [← eq t (by omega) (by omega)]
    exact unresolved _ (by omega) (by omega)
  have start := h.unresolved (t:=t) (by omega) atT (unresolved _ (by omega) (by omega))
  have same : ∀ i, i ≤ p → x (t+i) = x t := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hold : r (t+i.succ) = keep := by
        by_cases e : i.succ = p
        · rw [e, eq t (by omega) (by omega), start]
        · exact h.unresolved (by omega) (unresolved _ (by omega) (by omega))
            (unresolved _ (by omega) (by omega))
      rw [h.step _ (by omega),hold]
      exact ih (by omega)
  exact diff (same p (by omega))

def instruction (q : Int) := (first q,second q)

/-- S43 applied to an arbitrary six-bit estimate. -/
theorem repeat_margin {q : Nat → Int} (ok : Fits q) {p a b : Nat} (hp : 0 < p) (ha : 5 ≤ a)
    (large : 2^((WireLog.base p).log2+1) ≤ a+p-1)
    (rep : ∀ t, a ≤ t → t+p < b → instruction (q (t+p)) = instruction (q t)) :
    b + 3*(a+p-1).log2 < 2*(a+p-1) + 3*((WireLog.base p).log2+2) := by
  obtain ⟨hl,hr⟩ := follows ok
  have pair : ∀ t, a+p-1 ≤ t → t+p < b →
      cell (t+p) 0 = cell t 0 ∧ cell (t+p) 1 = cell t 1 := by
    intro t l u
    constructor
    · apply hl.lag hp (by omega)
      intro j e f; exact congrArg Prod.fst (rep j (by omega) (by omega))
    · apply hr.lag hp (by omega)
      intro j e f; exact congrArg Prod.snd (rep j (by omega) (by omega))
  have w : West cell := fun _ _ _ => rfl
  have edge : LeftmostAt cell 0 (-(0:Nat) : Int) := by
    constructor
    · rfl
    · intro i h
      simp [cell, show i ≠ 0 by omega]
  exact leftmost_masked_margin_log_three w edge hp large
    (fun t l u => (pair t l u).1) (fun t l u => by rw [(pair t l u).1,(pair t l u).2])

/-- There is a disagreement before the end of every sufficiently late
doubling interval, for any fixed lag, even after collapsing to commands. -/
theorem no_schedule {q : Nat → Int} (ok : Fits q) (p : Nat) (hp : 0 < p) :
    ∃ A, ∀ a, A ≤ a → ∃ t, a ≤ t ∧ t+p < 2*a ∧
      instruction (q (t+p)) ≠ instruction (q t) := by
  let k := (WireLog.base p).log2
  refine ⟨2^(k+p+4), ?_⟩
  intro a ha
  have g : 2^(k+1) ≤ a+p-1 := by
    have l : 2^(k+1) ≤ (2:Nat)^(k+p+4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha5 : 5 ≤ a := by
    have l : 2^4 ≤ (2:Nat)^(k+p+4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have lg : k+p+4 ≤ (a+p-1).log2 :=
    (Nat.le_log2 (by omega)).2 (by omega)
  apply Classical.byContradiction
  intro e
  have v := repeat_margin ok hp ha5 g (b:=2*a) (fun t l u =>
    Classical.byContradiction fun n => e ⟨t,l,u,n⟩)
  change 2*a+3*(a+p-1).log2 < 2*(a+p-1)+3*(k+2) at v
  omega

#print axioms fits_lower
#print axioms follows
#print axioms repeat_margin
#print axioms no_schedule

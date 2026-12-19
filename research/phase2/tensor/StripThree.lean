module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Reading two missing columns from the outside

Write X,A,B,Y for four consecutive columns. The nonlinear Rule 30 update
lets X and Y recover B after a lag of three dates and with one date of
look-ahead. Recover A by one inverse step, then continue both interiors
forward. The endpoint histories can come from independent initial rows.

For the singleton, a record of X,Y is therefore an age label. This last
step uses the finite-window form of Jen's left-edge argument from the kit.
-/
@[expose] public section

namespace TensorAge.StripThree

open Ruliology.CellularAutomata
open Rule30Jen (rule cell)
open Rule30Realization (evol evol_seed seed)
open Rule30FiniteMaskedJen (window_jen_col orCol)

/-- X at offsets 0 and 1, Y at offsets 0 through 4. -/
def readB (x₀ x₁ y₀ y₁ y₂ y₃ y₄ : Bool) : Bool :=
  if y₃ then !y₄
  else if y₁ then
    if y₂ then !x₁ else xor x₁ (xor x₀ (!y₀))
  else x₁

/-- Z is immediately east of Y, W immediately east of Z. Leave W₁ and Z₃
free, checking a stronger local fact than is needed for actual histories. -/
private theorem decoder : ∀ x₀ x₁ a₀ b₀ y₀ z₀ w₀ w₁ z₃ : Bool,
    let a₁ := rule x₀ a₀ b₀
    let b₁ := rule a₀ b₀ y₀
    let y₁ := rule b₀ y₀ z₀
    let z₁ := rule y₀ z₀ w₀
    let a₂ := rule x₁ a₁ b₁
    let b₂ := rule a₁ b₁ y₁
    let y₂ := rule b₁ y₁ z₁
    let z₂ := rule y₁ z₁ w₁
    let b₃ := rule a₂ b₂ y₂
    let y₃ := rule b₂ y₂ z₂
    let y₄ := rule b₃ y₃ z₃
    b₃ = readB x₀ x₁ y₀ y₁ y₂ y₃ y₄ := by decide +kernel

theorem readB_exact (u : Int → Bool) (t : Nat) (i : Int) :
    evol u (t+3) (i+2) = readB (evol u t i) (evol u (t+1) i)
      (evol u t (i+3)) (evol u (t+1) (i+3)) (evol u (t+2) (i+3))
      (evol u (t+3) (i+3)) (evol u (t+4) (i+3)) := by
  have a (k : Nat) : evol u (k+1) (i+1) =
      rule (evol u k i) (evol u k (i+1)) (evol u k (i+2)) := by
    rw [evol, show i+1-1=i by omega, show i+1+1=i+2 by omega]
  have b (k : Nat) : evol u (k+1) (i+2) =
      rule (evol u k (i+1)) (evol u k (i+2)) (evol u k (i+3)) := by
    rw [evol, show i+2-1=(i+1) by omega, show i+2+1=i+3 by omega]
  have y (k : Nat) : evol u (k+1) (i+3) =
      rule (evol u k (i+2)) (evol u k (i+3)) (evol u k (i+4)) := by
    rw [evol, show i+3-1=(i+2) by omega, show i+3+1=i+4 by omega]
  have z (k : Nat) : evol u (k+1) (i+4) =
      rule (evol u k (i+3)) (evol u k (i+4)) (evol u k (i+5)) := by
    rw [evol, show i+4-1=(i+3) by omega, show i+4+1=i+5 by omega]
  have h := decoder (evol u t i) (evol u (t+1) i) (evol u t (i+1))
    (evol u t (i+2)) (evol u t (i+3)) (evol u t (i+4)) (evol u t (i+5))
    (evol u (t+1) (i+5)) (evol u (t+3) (i+4))
  dsimp only at h
  rw [← a t, ← b t, ← y t, ← z t, ← a (t+1), ← b (t+1), ← y (t+1),
    ← z (t+1), ← b (t+2), ← y (t+2), ← y (t+3)] at h
  exact h

/-- Observe X and Y at the endpoints of the four-column strip. -/
def Agree (u v : Int → Bool) (a b : Nat) (i : Int) (n : Nat) :=
  ∀ s < n, evol u (a+s) i = evol v (b+s) i ∧
    evol u (a+s) (i+3) = evol v (b+s) (i+3)

private theorem equalB {u v : Int → Bool} {a b n : Nat} {i : Int}
    (h : Agree u v a b i n) (s : Nat) (hs : s+4 < n) :
    evol u (a+s+3) (i+2) = evol v (b+s+3) (i+2) := by
  rw [readB_exact, readB_exact]
  simp only [Nat.add_assoc]
  rw [(h s (by omega)).1, (h (s+1) (by omega)).1, (h s (by omega)).2,
    (h (s+1) (by omega)).2, (h (s+2) (by omega)).2, (h (s+3) (by omega)).2,
    (h (s+4) (by omega)).2]

/-- Six dates are enough to force both hidden bits from date 3.
After the observations end, the two bits at date n are still forced. -/
theorem recover {u v : Int → Bool} {a b n : Nat} {i : Int}
    (h : Agree u v a b i n) (hn : 6 ≤ n) (s : Nat) (hs : 3 ≤ s) (he : s ≤ n) :
    evol u (a+s) (i+1) = evol v (b+s) (i+1) ∧
    evol u (a+s) (i+2) = evol v (b+s) (i+2) := by
  induction hs with
  | refl =>
    have hb := equalB h 0 (by omega)
    have hc := equalB h 1 (by omega)
    refine ⟨?_,hb⟩
    rw [show i+1=i+2-1 by omega, Rule30FiniteConfigs.evol_left, Rule30FiniteConfigs.evol_left,
      show i+2+1=i+3 by omega, hb, hc, (h 3 (by omega)).2]
  | @step t ht ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hx,hy⟩ := h t (by omega)
    rw [Nat.add_succ, Nat.add_succ]
    constructor
    · rw [evol, evol, show i+1-1=i by omega, show i+1+1=i+2 by omega, hx, ha, hb]
    · rw [evol, evol, show i+2-1=i+1 by omega, show i+2+1=i+3 by omega, ha, hb, hy]

/-- Any leftmost-black start. Two records at i and i+3 cannot agree
when the later left edge can be read from the recovered pair. -/
theorem impossible {u : Int → Bool} {lo i : Int}
    (edge : u lo = true) (exterior : ∀ p, p < lo → u p = false)
    {a b n : Nat} (hab : a < b) (hn : 6 ≤ n) (inside : lo - (b : Int) - 3 ≤ i)
    (long : i - lo + b + 6 < n) (h : Agree u u a b i n) : False := by
  let m := (i - lo + b + 3).toNat
  have hm : i - (m : Int) = lo - ((b+3 : Nat) : Int) := by unfold m; omega
  have room : m+3 < n := by unfold m; omega
  refine window_jen_col (i:=i) (t₁:=a+3) (t₂:=b+3) edge exterior m (by omega) hm ?_ ?_
  · intro s hs
    rw [Nat.add_assoc,Nat.add_assoc b]
    exact (h (3+s) (by omega)).1
  · intro s hs
    unfold orCol
    rw [Nat.add_assoc, Nat.add_assoc b, (h (3+s) (by omega)).1,
      (recover h hn (3+s) (by omega) (by omega)).1]

/-- The first N ages of the singleton can be told apart using N+i+6
dates of the columns at i and i+3, for i nonnegative. -/
theorem age {a b N i : Nat} (ha : a < N) (hb : b < N)
    (obs : ∀ s < N+i+6, cell (a+s) i = cell (b+s) i ∧
      cell (a+s) (i+3) = cell (b+s) (i+3)) : a = b := by
  have edge : seed 0 = true := by decide
  have exterior : ∀ p, p < 0 → seed p = false := by
    intro p hp
    simp [seed, show p ≠ 0 by omega]
  have h : Agree seed seed a b i (N+i+6) := by
    intro s hs
    simp only [evol_seed]
    exact obs s hs
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro lt
    exact impossible (i:=i) (n:=N+i+6) edge exterior lt (by omega) (by omega) (by omega)
      (fun s hs => ⟨(h s hs).1.symm,(h s hs).2.symm⟩)
  · apply Nat.le_of_not_gt
    intro lt
    exact impossible edge exterior lt (by omega) (by omega) (by omega) h

/-! ### Why the delay and the observation length are necessary -/

private def east (b : Bool) (i : Int) : Bool :=
  if b then decide (1 ≤ i ∧ i ≤ 5) else decide (2 ≤ i ∧ i ≤ 3)

private def exampleRow (b : Bool) : Int → Bool :=
  Rule30Realization.conf (east b) (fun _ => true)

private theorem fixedX (b : Bool) (t : Nat) : evol (exampleRow b) t 0 = true :=
  (Rule30Realization.realize (east b) (fun _ => true)).2 _

/-- The first five cells from X east are 10101 forever from date 3.
The last black shields the strip from all further eastern cells. -/
private theorem settled (b : Bool) (n : Nat) :
    evol (exampleRow b) (3+n) 1 = false ∧ evol (exampleRow b) (3+n) 2 = true ∧
    evol (exampleRow b) (3+n) 3 = false ∧ evol (exampleRow b) (3+n) 4 = true := by
  induction n with
  | zero => cases b <;> decide +kernel
  | succ n ih =>
    obtain ⟨ha,hb,hy,hz⟩ := ih
    rw [Nat.add_succ]
    have step (i : Int) :
        evol (exampleRow b) (3+n+1) i = rule (evol (exampleRow b) (3+n) (i-1))
          (evol (exampleRow b) (3+n) i) (evol (exampleRow b) (3+n) (i+1)) := rfl
    rw [step 1, step 2, step 3, step 4,
      show (1:Int)-1=0 by decide, show (1:Int)+1=2 by decide,
      show (2:Int)-1=1 by decide, show (2:Int)+1=3 by decide,
      show (3:Int)-1=2 by decide, show (3:Int)+1=4 by decide,
      show (4:Int)-1=3 by decide, fixedX, ha, hb, hy, hz]
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- Even agreement of both endpoints forever can leave BOTH bits
of the interior undetermined at date 2. -/
theorem delay_sharp :
    ∃ u v, (∀ n, Agree u v 0 0 0 n) ∧ evol u 2 1 ≠ evol v 2 1 ∧
      evol u 2 2 ≠ evol v 2 2 := by
  refine ⟨exampleRow false, exampleRow true, ?_, by decide +kernel, by decide +kernel⟩
  intro n s _
  rw [Nat.zero_add]
  refine ⟨(fixedX _ _).trans (fixedX _ _).symm, ?_⟩
  change evol (exampleRow false) s 3 = evol (exampleRow true) s 3
  match s with
  | 0 | 1 | 2 => decide +kernel
  | k+3 =>
    rw [Nat.add_comm k 3, (settled false k).2.2.1, (settled true k).2.2.1]

private def finiteExample (b : Bool) (i : Int) : Bool :=
  decide (-1 ≤ i ∧ i ≤ 0) || east b i

/-- Five dates cannot replace six in recover, even for finite starts. -/
theorem length_sharp :
    ∃ u v, Agree u v 0 0 0 5 ∧ evol u 3 1 ≠ evol v 3 1 ∧
      (∀ i, i < -1 ∨ 5 < i → u i = false ∧ v i = false) := by
  refine ⟨finiteExample false, finiteExample true, ?_, by decide +kernel, ?_⟩
  · intro s hs
    match s with
    | 0 | 1 | 2 | 3 | 4 => decide +kernel
    | _ + 5 => omega
  · intro i hi
    simp [finiteExample, east, show ¬ (-1 ≤ i ∧ i ≤ 0) by omega,
      show ¬ (1 ≤ i ∧ i ≤ 5) by omega, show ¬ (2 ≤ i ∧ i ≤ 3) by omega]

end TensorAge.StripThree

module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Reading two columns separated by one hidden cell

For X,A,Y consecutive, A is determined by observing X,Y unless both
histories are blank on the outer columns for almost all of the window.
Then each A is constant there. On the same orbit, overlapping dates
exclude that ambiguity even without any moving edge. Then apply the
finite-window form of masked Jen. Arbitrary histories do admit the all-white / checkerboard ambiguity.
-/
@[expose] public section

namespace TensorAge.StripTwo

open Ruliology.CellularAutomata
open Rule30Jen (rule cell)
open Rule30Realization (evol evol_seed seed)
open Rule30FiniteMaskedJen (window_jen_col orCol)

def Agree (u v : Int → Bool) (a b : Nat) (i : Int) (n : Nat) :=
  ∀ s < n, evol u (a+s) i = evol v (b+s) i ∧
    evol u (a+s) (i+2) = evol v (b+s) (i+2)

private theorem step (u : Int → Bool) (t : Nat) (i : Int) :
    evol u (t+1) (i+1) = rule (evol u t i) (evol u t (i+1)) (evol u t (i+2)) := by
  rw [evol, show i+1-1=i by omega, show i+1+1=i+2 by omega]

/-- Read A backwards from the first black Y. If Y stays white for
three ticks and X starts black then A has to start white. -/
def readA (x₀ x₁ y₀ y₁ y₂ y₃ : Bool) : Bool :=
  if y₀ then !y₁ else if y₁ then xor x₀ (!y₂)
  else if y₂ then xor x₀ (xor x₁ (!y₃)) else false

private theorem decoder : ∀ x₀ x₁ a₀ y₀ z₀ w₀ z₂ : Bool,
    let a₁ := rule x₀ a₀ y₀
    let y₁ := rule a₀ y₀ z₀
    let z₁ := rule y₀ z₀ w₀
    let a₂ := rule x₁ a₁ y₁
    let y₂ := rule a₁ y₁ z₁
    let y₃ := rule a₂ y₂ z₂
    (x₀ || y₀ || y₁ || y₂) = true →
      a₀ = readA x₀ x₁ y₀ y₁ y₂ y₃ := by decide +kernel

theorem readA_exact (u : Int → Bool) (t : Nat) (i : Int)
    (h : (evol u t i || evol u t (i+2) || evol u (t+1) (i+2) ||
      evol u (t+2) (i+2)) = true) :
    evol u t (i+1) = readA (evol u t i) (evol u (t+1) i)
      (evol u t (i+2)) (evol u (t+1) (i+2)) (evol u (t+2) (i+2)) (evol u (t+3) (i+2)) := by
  have e := decoder (evol u t i) (evol u (t+1) i) (evol u t (i+1)) (evol u t (i+2))
    (evol u t (i+3)) (evol u t (i+4)) (evol u (t+2) (i+3))
  dsimp only at e
  have hy (r : Nat) := step u r (i+1)
  have hz := step u t (i+2)
  simp only [show i+1+1=i+2 by omega, show i+1+2=i+3 by omega] at hy
  rw [show i+2+1=i+3 by omega, show i+2+2=i+4 by omega] at hz
  rw [← step u t i, ← hy t, ← hz, ← step u (t+1) i, ← hy (t+1), ← hy (t+2)] at e
  exact e h

private theorem blank {u v : Int → Bool} {a b n : Nat} {i : Int}
    (h : Agree u v a b i n) (s : Nat) (hs : s+3 < n)
    (d : evol u (a+s) (i+1) ≠ evol v (b+s) (i+1)) :
    evol u (a+s) i = false ∧ evol u (a+s) (i+2) = false := by
  have h0 := h s (by omega)
  have h1 := h (s+1) (by omega)
  have h2 := h (s+2) (by omega)
  have h3 := h (s+3) (by omega)
  by_cases k : (evol u (a+s) i || evol u (a+s) (i+2) ||
      evol u (a+s+1) (i+2) || evol u (a+s+2) (i+2)) = true
  · have kv := k
    rw [Nat.add_assoc a s 1, Nat.add_assoc a s 2, h0.1, h0.2, h1.2, h2.2] at kv
    rw [← Nat.add_assoc b s 1, ← Nat.add_assoc b s 2] at kv
    apply False.elim
    apply d
    rw [readA_exact u _ _ k, readA_exact v _ _ kv]
    simp only [Nat.add_assoc]
    rw [h0.1,h1.1,h0.2,h1.2,h2.2,h3.2]
  · simp at k
    exact k.1.1

/-- Under an initial disagreement the two hidden columns each stay
constant through date n−3 and X stays white through date n−4. -/
theorem ambiguous {u v : Int → Bool} {a b n : Nat} {i : Int}
    (h : Agree u v a b i n) (d : evol u a (i+1) ≠ evol v b (i+1))
    (s : Nat) (hs : s+3 < n) :
    evol u (a+s) i = false ∧ evol u (a+s) (i+2) = false ∧
    evol u (a+s+1) (i+1) = evol u (a+s) (i+1) ∧
    evol v (b+s+1) (i+1) = evol v (b+s) (i+1) := by
  have diff : ∀ k, k+3 < n → evol u (a+k) (i+1) ≠ evol v (b+k) (i+1) := by
    intro k hk
    induction k with
    | zero => exact d
    | succ k ihk =>
      have dx := ihk (by omega)
      have z := blank h k (by omega) dx
      obtain ⟨x,y⟩ := h k (by omega)
      rw [Nat.add_succ,Nat.add_succ,step u,step v,← x,← y,z.1,z.2]
      simpa [rule] using dx
  have z := blank h s hs (diff _ hs)
  obtain ⟨x,y⟩ := h s (by omega)
  refine ⟨z.1,z.2,?_⟩
  rw [step u,step v,← x,← y,z.1,z.2]
  simp [rule]

/-- The inner column is recovered on a shared orbit, independent of
any spatial support assumption. The window needs just three dates beyond the lag. -/
theorem overlap {u : Int → Bool} {i : Int} {a b n : Nat}
    (hab : a < b) (lag : b-a+3 ≤ n) (h : Agree u u a b i n) :
    evol u a (i+1) = evol u b (i+1) := by
  by_cases d : evol u a (i+1) = evol u b (i+1)
  · exact d
  have same (s : Nat) (hs : s+3 ≤ n) : evol u a (i+1) = evol u (a+s) (i+1) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Nat.add_succ, (ambiguous h d s (by omega)).2.2.1]
      exact ih (by omega)
  simpa only [show a+(b-a)=b by omega] using same _ lag

private theorem recovered {u : Int → Bool} {lo i : Int}
    (edge : u lo = true) (exterior : ∀ p, p < lo → u p = false)
    {a b n : Nat} (hab : a < b) (inside : lo - (b : Int) ≤ i)
    (long : i - lo + b < n) (h : Agree u u a b i n)
    (d : evol u a (i+1) = evol u b (i+1)) : False := by
    have eq (s : Nat) (hs : s < n) : evol u (a+s) (i+1) = evol u (b+s) (i+1) := by
      induction s with
      | zero => exact d
      | succ s ih =>
        obtain ⟨x,y⟩ := h s (by omega)
        rw [Nat.add_succ,Nat.add_succ,step,step,x,y,ih (by omega)]
    let m := (i-lo+b).toNat
    have hm : i - (m:Int) = lo - b := by unfold m; omega
    apply window_jen_col (i:=i) edge exterior m hab hm
    · intro s hs
      exact (h s (by unfold m at hs; omega)).1
    · intro s hs
      have hn : s < n := by unfold m at hs; omega
      unfold orCol
      rw [(h s hn).1,eq s hn]

/-- Different ages under a common left edge cannot agree at both
outer columns when the window reaches the edge and extends three dates past the lag. -/
theorem impossible {u : Int → Bool} {lo i : Int}
    (edge : u lo = true) (exterior : ∀ p, p < lo → u p = false)
    {a b n : Nat} (hab : a < b) (inside : lo - (b : Int) ≤ i)
    (long : i - lo + b < n) (lag : b-a+3 ≤ n) (h : Agree u u a b i n) : False :=
  recovered edge exterior hab inside long h (overlap hab lag h)

/-- For the singleton remove the lag slack by checking only the
cases in which the earlier recording starts within one of the edge. -/
theorem seed_impossible {a b i n : Nat} (hab : a < b) (long : b+i < n)
    (h : Agree seed seed a b i n) : False := by
  have edge : seed 0 = true := by decide
  have exterior : ∀ p, p < 0 → seed p = false := by
    intro p hp
    simp [seed, show p ≠ 0 by omega]
  apply recovered edge exterior hab (by omega) (by omega) h
  by_cases lag : b-a+3 ≤ n
  · exact overlap hab lag h
  have small : (a=0 ∧ i=0) ∨ (a=1 ∧ i=0) ∨ (a=0 ∧ i=1) := by omega
  by_cases d : evol seed a (↑i+1) = evol seed b (↑i+1)
  · exact d
  exfalso
  rcases small with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases hn : 3 < n
    · exact (by decide +kernel : evol seed (0+0) 0 ≠ false) (ambiguous h d 0 hn).1
    have t : b=1 ∨ b=2 := by omega
    rcases t with rfl | rfl
    · exact (by decide +kernel : evol seed (0+1) 0 ≠ evol seed (1+1) 0) (h 1 (by omega)).1
    · exact (by decide +kernel : evol seed (0+0) 0 ≠ evol seed (2+0) 0) (h 0 (by omega)).1
  · by_cases hn : 3 < n
    · exact (by decide +kernel : evol seed (1+0) 0 ≠ false) (ambiguous h d 0 hn).1
    obtain rfl : b=2 := by omega
    exact (by decide +kernel : evol seed (1+0) 0 ≠ evol seed (2+0) 0) (h 0 (by omega)).1
  · by_cases hn : 4 < n
    · exact (by decide +kernel : evol seed (0+1) 1 ≠ false) (ambiguous h d 1 hn).1
    have t : b=1 ∨ b=2 := by omega
    rcases t with rfl | rfl
    · exact (by decide +kernel : evol seed (0+0) 1 ≠ evol seed (1+0) 1) (h 0 (by omega)).1
    · exact (by decide +kernel : evol seed (0+1) 3 ≠ evol seed (2+1) 3) (h 1 (by omega)).2

/-- The first N starting ages are separated by N+i readings
at columns i and i+2 of the singleton, for every nonnegative i. -/
theorem age {N a b i : Nat} (ha : a < N) (hb : b < N)
    (obs : ∀ s < N+i, cell (a+s) i = cell (b+s) i ∧
      cell (a+s) (i+2) = cell (b+s) (i+2)) : a = b := by
  have h : Agree seed seed a b i (N+i) := by
    intro s hs
    simp only [evol_seed]
    exact obs s hs
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro lt
    exact seed_impossible (i:=i) (n:=N+i) lt (by omega)
      (fun s hs => ⟨(h s hs).1.symm,(h s hs).2.symm⟩)
  · apply Nat.le_of_not_gt
    intro lt
    exact seed_impossible lt (by omega) h

end TensorAge.StripTwo

module

public import StripThree

/-!
# Reading an isolated-white clock from either parity three sites west

As in StripThree, the sites X,A,B,Y are consecutive from west to east.
At an isolated white in Y, the hidden B has two independent descriptions
in terms of X and the clock. Thus one of two consecutive readings suffices.
Either fixed parity is one such schedule.

Related kit arguments use selected sources on an isolated-white tail
(Rule30SourceArrivals) and white-phase gates on an alternating tail
(Rule30WesternGateBudget). Here the auxiliary readings are single cells
three sites to the west. The age bound uses Rule30FiniteMaskedJen.
-/
@[expose] public section

namespace TensorAge.StripParity
open Ruliology.CellularAutomata
open Rule30Jen (rule cell EventuallyPeriodic)
open Rule30Realization (evol seed evol_seed)
open Rule30FiniteMaskedJen (window_jen_col orCol)

/-- At the black before the isolated white B is black. This fixes the OR
at A there. The other OR one tick earlier is determined by the colour of Y.
The eastern inputs z₀, …, z₃ need not form a genuine history. -/
private theorem bits : ∀ x₀ x₁ a₀ b₀ y₀ z₀ z₁ z₂ z₃ : Bool,
    let a₁ := rule x₀ a₀ b₀
    let b₁ := rule a₀ b₀ y₀
    let y₁ := rule b₀ y₀ z₀
    let a₂ := rule x₁ a₁ b₁
    let b₂ := rule a₁ b₁ y₁
    let y₂ := rule b₁ y₁ z₁
    let b₃ := rule a₂ b₂ y₂
    let y₃ := rule b₂ y₂ z₂
    let y₄ := rule b₃ y₃ z₃
    y₁ = true → y₂ = false → y₃ = true →
      b₂ = xor x₀ y₀ ∧ b₂ = xor x₁ y₄ := by decide +kernel

/-- For white Y at t+2 between two blacks, X at t and X at t+1
each encode B at t+2. The two corrections are Y at t and Y at t+4. -/
theorem isolated (u : Int → Bool) (t : Nat) (i : Int)
    (pre : evol u (t+1) i = true) (white : evol u (t+2) i = false)
    (post : evol u (t+3) i = true) :
    evol u (t+2) (i-1) = xor (evol u t (i-3)) (evol u t i) ∧
    evol u (t+2) (i-1) = xor (evol u (t+1) (i-3)) (evol u (t+4) i) := by
  have a (s : Nat) : evol u (s+1) (i-2) = rule (evol u s (i-3))
      (evol u s (i-2)) (evol u s (i-1)) := by
    rw [evol,show i-2-1=i-3 by omega,show i-2+1=i-1 by omega]
  have b (s : Nat) : evol u (s+1) (i-1) = rule (evol u s (i-2))
      (evol u s (i-1)) (evol u s i) := by
    rw [evol,show i-1-1=i-2 by omega,show i-1+1=i by omega]
  have y (s : Nat) : evol u (s+1) i = rule (evol u s (i-1))
      (evol u s i) (evol u s (i+1)) := rfl
  have h := bits (evol u t (i-3)) (evol u (t+1) (i-3)) (evol u t (i-2))
    (evol u t (i-1)) (evol u t i) (evol u t (i+1)) (evol u (t+1) (i+1))
    (evol u (t+2) (i+1)) (evol u (t+3) (i+1))
  dsimp only at h
  rw [← a t, ← b t, ← y t, ← a (t+1), ← b (t+1), ← y (t+1),
    ← b (t+2), ← y (t+2), ← y (t+3)] at h
  exact h pre white post

def No00 (u : Int → Bool) (a : Nat) (i : Int) (n : Nat) :=
  ∀ s, s+1 < n → evol u (a+s) i = false → evol u (a+(s+1)) i = true

def MatchY (u v : Int → Bool) (a b : Nat) (i : Int) (n : Nat) :=
  ∀ s < n, evol u (a+s) i = evol v (b+s) i

/-- For each white at s+2, one of the two readings at s,s+1 agrees.
No observation of X is demanded at any other time. -/
def Cover (u v : Int → Bool) (a b : Nat) (i : Int) (n : Nat) :=
  ∀ s, s+4 < n → evol u (a+(s+2)) i = false →
    evol u (a+s) (i-3) = evol v (b+s) (i-3) ∨
    evol u (a+(s+1)) (i-3) = evol v (b+(s+1)) (i-3)

private theorem black (u : Int → Bool) (t : Nat) (i : Int)
    (on : evol u t i = true) : evol u t (i-1) = !(evol u (t+1) i) := by
  rw [evol, on]
  cases evol u t (i-1) <;> rfl

/-- Recover the immediate western neighbour after dropping two readings
at each end. This also applies to independent histories. -/
theorem recover {u v : Int → Bool} {a b n : Nat} {i : Int}
    (gap : No00 u a i n) (y : MatchY u v a b i n) (x : Cover u v a b i n)
    (s : Nat) (hs : s+4 < n) :
    evol u (a+2+s) (i-1) = evol v (b+2+s) (i-1) := by
  rw [show a+2+s=a+s+2 by omega,show b+2+s=b+s+2 by omega]
  have he (k : Nat) (hk : k ≤ 4) : evol u (a+s+k) i = evol v (b+s+k) i := by
    rw [Nat.add_assoc,Nat.add_assoc b]
    exact y _ (by omega)
  cases c : evol u (a+s+2) i with
  | true =>
    rw [black _ _ _ c, black _ _ _ ((he 2 (by omega)).symm.trans c)]
    exact congrArg (!·) (he 3 (by omega))
  | false =>
    have left : evol u (a+s+1) i = true := by
      cases l : evol u (a+s+1) i with
      | true => rfl
      | false =>
        have hc := gap (s+1) (by omega) (by rwa [← Nat.add_assoc])
        rw [show a+(s+1+1)=a+s+2 by omega, c] at hc
        contradiction
    have right := gap (s+2) (by omega) (by rwa [← Nat.add_assoc])
    rw [show a+(s+2+1)=a+s+3 by omega] at right
    have U := isolated u (a+s) i left c right
    have V := isolated v (b+s) i ((he 1 (by omega)).symm.trans left)
      ((he 2 (by omega)).symm.trans c) ((he 3 (by omega)).symm.trans right)
    rcases x s hs (by rwa [← Nat.add_assoc]) with h | h
    · rw [U.1, V.1, h, y s (by omega)]
    · rw [← Nat.add_assoc, ← Nat.add_assoc b] at h
      rw [U.2, V.2, h, he 4 (by omega)]

/-- The hidden pair yields the usual left-edge contradiction. -/
theorem impossible {u : Int → Bool} {lo i : Int}
    (edge : u lo = true) (exterior : ∀ p, p < lo → u p = false)
    {a b n : Nat} (hab : a < b) (inside : lo - b - 1 ≤ i)
    (long : i - lo + b + 5 < n) (gap : No00 u a i n)
    (y : MatchY u u a b i n) (x : Cover u u a b i n) : False := by
  let m := (i - lo + b + 1).toNat
  have hm : i-1 - (m : Int) = lo - ((b+2 : Nat) : Int) := by unfold m; omega
  have room : m+4 < n := by unfold m; omega
  refine window_jen_col (i:=i-1) (t₁:=a+2) (t₂:=b+2) edge exterior m (by omega) hm ?_ ?_
  · intro s hs
    exact recover gap y x s (by omega)
  · intro s hs
    unfold orCol
    rw [recover gap y x s (by omega), show i-1+1=i by omega,
      Nat.add_assoc a, Nat.add_assoc b, y (2+s) (by omega)]

/-- In a singleton window with no consecutive whites in the centre,
the centre and either one parity of column −3 distinguish ages below N.
The parity is relative to the start of each record. -/
theorem age {a b N r : Nat} (hr : r < 2) (ha : a < N) (hb : b < N)
    (iso : ∀ s, s+1 < N+5 → cell (a+s) 0 = false → cell (a+(s+1)) 0 = true)
    (clock : ∀ s < N+5, cell (a+s) 0 = cell (b+s) 0)
    (west : ∀ s < N+5, s%2 = r → cell (a+s) (-3) = cell (b+s) (-3)) :
    a = b := by
  have edge : seed 0 = true := by decide
  have exterior : ∀ p, p < 0 → seed p = false := by
    intro p hp
    simp [seed, show p ≠ 0 by omega]
  have gap : No00 seed a 0 (N+5) := by
    intro s hs
    simp only [evol_seed]
    exact iso s hs
  have y : MatchY seed seed a b 0 (N+5) := by
    intro s hs
    simp only [evol_seed]
    exact clock s hs
  have x : Cover seed seed a b 0 (N+5) := by
    intro s hs _
    simp only [evol_seed, show (0:Int)-3 = -3 by decide]
    by_cases h : s%2 = r
    · exact Or.inl (west s (by omega) h)
    · exact Or.inr (west (s+1) (by omega) (by omega))
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro lt
    have y' : MatchY seed seed b a 0 (N+5) := fun s hs => (y s hs).symm
    have gap' : No00 seed b 0 (N+5) := by
      intro s hs h
      rw [y' _ hs]
      exact gap s hs ((y _ (by omega)).trans h)
    have x' : Cover seed seed b a 0 (N+5) := by
      intro s hs h
      exact Or.imp Eq.symm Eq.symm (x s hs ((y _ (by omega)).trans h))
    exact impossible edge exterior lt (by omega) (by omega) gap' y' x'
  · apply Nat.le_of_not_gt
    intro lt
    exact impossible edge exterior lt (by omega) (by omega) gap y x

private theorem multiples {f : Nat → Bool} {T p : Nat}
    (h : ∀ t ≥ T, f (t+p) = f t) {t : Nat} (ht : T ≤ t) (k : Nat) :
    f (t + k*p) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- Under an eventual periodic centre with isolated whites, both
decimations of the third western column are individually aperiodic. -/
theorem each_parity_aperiodic {r : Nat} (hr : r < 2)
    (clock : EventuallyPeriodic (fun t => cell t 0))
    (gaps : ∃ W, ∀ t ≥ W, cell t 0 = false → cell (t+1) 0 = true) :
    ¬ EventuallyPeriodic (fun t => cell (2*t+r) (-3)) := by
  obtain ⟨T,p,hp,y⟩ := clock
  obtain ⟨W,g⟩ := gaps
  rintro ⟨S,q,hq,x⟩
  let t := T+W+S
  let a := 2*t
  let b := a+2*(p*q)
  have pos := Nat.mul_pos hp hq
  have lt : a < b := by unfold b; omega
  have eq := age (a:=a) (b:=b) (N:=b+1) hr (by omega) (by omega) (by
    intro s _ h
    rw [← Nat.add_assoc]
    exact g _ (by unfold a t; omega) h) (by
    intro s _
    have he := multiples (f:=fun j => cell j 0) y (t:=a+s) (by unfold a t; omega) (2*q)
    rw [Nat.mul_assoc, Nat.mul_comm q p, show a+s+2*(p*q)=b+s by unfold b; omega] at he
    exact he.symm) (by
    intro s _ hs
    have he := multiples (f:=fun j => cell (2*j+r) (-3)) x (t:=t+s/2)
      (by unfold t; omega) p
    change cell (2*(t+s/2+p*q)+r) (-3) = cell (2*(t+s/2)+r) (-3) at he
    rw [show 2*(t+s/2+p*q)+r=b+s by unfold b a; omega,
      show 2*(t+s/2)+r=a+s by unfold a; omega] at he
    exact he.symm)
  omega

end TensorAge.StripParity

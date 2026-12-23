module
public import Ruliology.CellularAutomata.Rule30Prize

/-! A certificate in the integer formulation. A signed sum of 26 actual
observations gives one in the A slot, zero in every clock and word slot. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Unit

def row : Nat → Nat
  | 0 => 1
  | t+1 =>
    let x := row t
    x ^^^ ((2*x) ||| (4*x))

/-- Test each of the n possible starts of the k-bit word w. -/
def occ (x k w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => occ x k w n + if (x >>> n) % (2^k) = w then 1 else 0

def count (t k w : Nat) : Int := occ (row t) k w (2*t+2-k)

def A : Nat → Int
  | 0 => 0
  | j+1 => A j + count (2*j) 4 0 - count (2*j) 4 9

def hist (t : Nat) : List Int :=
  [1,2,3,4].flatMap fun k => (List.range (2^k)).map (count t k)

def observe (j : Nat) : List Int :=
  [A j, 1, ↑j, ↑(j*(j-1)/2)] ++ hist (2*j) ++ hist (2*j+1) ++ hist (2*j+2)

def weights : List Int := [
  175975687190, -664656973670, 140902443231, 485338789751, 180687679901,
  -525383326999, -378142637742, 795027962053, 89319937305, 395811973001,
  -527131610312, 16498351420, -270757042073, -232983317358, 827745977531,
  -1102058980568, 526871418141, 357829222573, -273576364570, 62531154337,
  -293648962892, 393082230672, -406642935279, 176138781506, -23871960907,
  75092503758]

def addMul (k : Int) (x y : List Int) := List.zipWith (fun a b => k*a+b) x y

def combine : Nat → List Int → List Int
  | _, [] => List.replicate 94 0
  | j, k::ks => addMul k (observe j) (combine (j+1) ks)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate : combine 4 weights = 1 :: List.replicate 93 0 := by
  decide +kernel

/-- Applies in particular to the solution set of any family of homogeneous
linear equations or congruences. The constant slot represents affine laws. -/
theorem unit (P : List Int → Prop) (zero : P (List.replicate 94 0))
    (closed : ∀ (k : Int) (x y : List Int), P x → P y → P (addMul k x y))
    (holds : ∀ j : Nat, 4 ≤ j → j ≤ 29 → P (observe j)) :
    P (1 :: List.replicate 93 0) := by
  have combo (ks : List Int) (j : Nat) (lo : 4 ≤ j) (hi : j + ks.length ≤ 30) :
      P (combine j ks) := by
    induction ks generalizing j with
    | nil => exact zero
    | cons k ks ih =>
      simp only [List.length_cons] at hi
      exact closed _ _ _ (holds j lo (by omega)) (ih (j+1) (by omega) (by omega))
  rw [← certificate]
  exact combo weights 4 (by decide) (by decide)

private theorem unchanged (k : Int) (xs : List Int) :
    addMul k (List.replicate xs.length 0) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    change (k*0+x) :: addMul k (List.replicate xs.length 0) xs = x :: xs
    simp [ih]

/-- Once the laws accept one value for A, they accept any other integer
with exactly the same remaining 93 slots. No reachability is asserted. -/
theorem replaceA (P : List Int → Prop) (zero : P (List.replicate 94 0))
    (closed : ∀ (k : Int) (x y : List Int), P x → P y → P (addMul k x y))
    (holds : ∀ j : Nat, 4 ≤ j → j ≤ 29 → P (observe j))
    (a b : Int) (xs : List Int) (len : xs.length = 93) (ha : P (a::xs)) :
    P (b::xs) := by
  have h := closed (b-a) _ _ (unit P zero closed holds) ha
  change P (((b-a)*1+a) :: addMul (b-a) (List.replicate 93 0) xs) at h
  rwa [show (b-a)*1+a = b by omega, ← len, unchanged] at h

end Ruliology.CellularAutomata.Rule30Unit

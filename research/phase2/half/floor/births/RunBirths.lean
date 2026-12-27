import Std

/-! Checks accompanying R456. These lemmas certify finite word tests and the uniform
coefficient calculation. Counting the disjoint runs in a rectangle is a separate hand proof. -/

namespace RunBirths
set_option autoImplicit false

/- Low bit west. Each step drops one site on each side of the valid part. -/
def step (x : Nat) : Nat := x ^^^ ((x >>> 1) ||| (x >>> 2))

def later (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step (later x t)

def bits (x i n : Nat) := (x >>> i) % 2^n

/-- The first white is at bit i+1. Its parent at that same site was black. -/
def small (x t i : Nat) : Nat :=
  if bits (later x (t-1)) (i+2) 1 == 1 then
    if bits (later x t) i 3 == 5 then 1
    else if bits (later x t) i 4 == 9 then 2 else 0
  else 0

def source (k pad : Nat) : Nat := 2^k + 2^(k+1)*pad

theorem five : ∀ p : Fin 64, let s := small (source 5 p.val) 3 0
    s = 1 ∨ s = 2 := by decide +kernel

theorem seven : ∀ p : Fin 64, let x := source 7 p.val
    small x 3 2 + small x 4 0 = 3 := by decide +kernel

def triple (x t : Nat) : Bool :=
  bits (later x t) (20-2*t) 5 == 17 && bits (later x (t-1)) (22-2*t) 1 == 1

set_option maxHeartbeats 2500000 in
theorem sixteen : ∀ p : Fin 256, let x := source 16 p.val
    (triple x 7 || triple x 8 || triple x 9 || triple x 10) = true := by decide +kernel

/- Given two eastern bits and a requested word, reconstruct the missing western
bits from east to west. Each local equation has a unique solution for its left bit. -/
def pre (x tail : Nat) : Nat → Nat
  | 0 => tail
  | n+1 =>
    let z := pre (x >>> 1) tail n
    2*z + ((x%2) ^^^ (if z%4 == 0 then 0 else 1))

def fresh (parent third i : Nat) : Bool :=
  bits parent (i+2) 1 == 1 && bits third i 6 != 32

def back (x n p : Nat) (test : Nat → Nat → Bool) : Bool :=
  let a := pre x (p%4) n
  let b := pre a ((p/4)%4) (n+2)
  let c := pre b (p/16) (n+4)
  test a c

/-- For 1001001 at least one double is new and is not a five-white target. -/
theorem lastPair : ∀ p : Fin 64,
    back 73 7 p.val (fun a c => fresh a c 0 || fresh a c 3) = true := by decide +kernel

/-- For 10010010010 this holds for the first double. -/
theorem earlyPair : ∀ p : Fin 64,
    back 585 11 p.val (fun a c => fresh a c 0) = true := by decide +kernel

def half (j : Nat) := (j+1)/2
def a (j : Nat) := (j-3)/2
def h (j : Nat) := a j / 2
def e (j : Nat) := max (if 8 ≤ j then 1 else 0) (j/3 - 2)
def f (j : Nat) := (j-14)/2

def u (j : Nat) := 3*(j/2) + j%2
def v (j : Nat) := (j/2)*(j/2+4) + j%2*(j/2+2)
def U (j : Nat) := u j + a j + 2*h j + 3*e j + f j
def V (j : Nat) := v j + 2*a j + 3*h j + 5*e j + 2*f j

theorem shiftU (j : Nat) (hj : 14 ≤ j) : U (j+12) = U j + 48 := by
  unfold U u h a e f
  split <;> split <;> omega

theorem shiftV (j : Nat) (hj : 14 ≤ j) : V (j+12) = V j + 6*j + 113 := by
  have sv : v (j+12) = v j + 6*j + 60 := by
    unfold v
    rw [show (j+12)/2 = j/2 + 6 by omega, show (j+12)%2 = j%2 by omega]
    have : j = 2*(j/2) + j%2 := by omega
    grind
  unfold V
  rw [sv]
  unfold h a e f
  split <;> split <;> omega

theorem slope (j : Nat) (hj : 14 ≤ j) :
    8*(6*j+113) ≤ 6*U j + 48*(half j + 22) := by
  unfold U u h a e f half
  split <;> omega

theorem smallLengths : ∀ j : Fin 26, 4 ≤ j.val →
    8 * V j.val ≤ (half j.val + 16) * U j.val := by decide +kernel

theorem allLengths (j : Nat) (hj : 4 ≤ j) : 8 * V j ≤ (half j + 16) * U j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases H : j < 26
    · exact smallLengths ⟨j,H⟩ hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+12 := ⟨j-12, by omega⟩
    have hk : 14 ≤ k := by omega
    have hi := ih k (by omega) (by omega)
    have hs := slope k hk
    rw [shiftU _ hk, shiftV _ hk, show half (k+12) = half k + 6 by unfold half; omega]
    grind

theorem eight (j r : Nat) (hj : 4 ≤ j) (hr : j ≤ 2*r) :
    8 * V j ≤ (r+16)*U j :=
  Nat.le_trans (allLengths j hj) (Nat.mul_le_mul_right _ (by unfold half; omega))

theorem throughSix : ∀ j : Fin 7, 4 ≤ j.val → 10 * V j.val ≤ 23 * U j.val := by
  decide +kernel

theorem throughEight : ∀ j : Fin 9, 4 ≤ j.val → 14 * V j.val ≤ 33 * U j.val := by
  decide +kernel

def total (w : Nat → Nat) (L : List Nat) : Nat := (L.map w).sum

theorem addTotals (L : List Nat) :
    total U L = total u L + total a L + 2*total h L + 3*total e L + total f L ∧
    total V L = total v L + 2*total a L + 3*total h L + 5*total e L + 2*total f L := by
  induction L with
  | nil => decide
  | cons j t ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    unfold U V at *
    omega

/-- Count the three short lengths separately. The three hypotheses on B enforce
the available number of short births, including the injectivity constraint. -/
theorem combine (L : List Nat) (c z B₁ B₂ B₃ : Nat)
    (hcoeff : ∀ j ∈ L, c * V j ≤ (z+2*c) * U j)
    (h12 : total a L + total e L ≤ B₁ + B₂)
    (h2 : total h L + total e L ≤ B₂)
    (h3 : total f L ≤ 4*B₃) :
    c * (total v L + 2*B₁ + 5*B₂ + 8*B₃) ≤
      (z+2*c) * (total u L + B₁ + 3*B₂ + 4*B₃) := by
  have hs : c * total V L ≤ (z+2*c) * total U L := by
    clear h12 h2 h3
    induction L with
    | nil => simp [total]
    | cons j t ih =>
      have hn := hcoeff j (by simp)
      have ht := ih (fun k hk => hcoeff k (by simp [hk]))
      simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ht hn ⊢
      omega
  rw [(addTotals L).1, (addTotals L).2] at hs
  have hA := Nat.mul_le_mul_left z h12
  have hB := Nat.mul_le_mul_left (2*z+c) h2
  have hC := Nat.mul_le_mul_left z h3
  grind

/-- Convert a lifetime bound to a rectangle estimate. The hand proof supplies
the two covering inequalities hWhite and hSpin from the Rule 30 diagram. -/
theorem boundary (c z A B X Y margin edge : Nat)
    (hWhite : A + X ≤ B + Y + margin)
    (hSpin : X ≤ B + edge)
    (hXY : c*Y ≤ (z+2*c)*X) :
    c*A ≤ (z+2*c)*B + (z+c)*edge + c*margin := by
  have := Nat.mul_le_mul_left c hWhite
  have hx := Nat.mul_le_mul_left (z+c) hSpin
  grind

theorem eight_of_counts (L : List Nat) (r K N B B₁ B₂ B₃ : Nat)
    (lengths : ∀ j ∈ L, 4 ≤ j ∧ j ≤ 2*r)
    (h12 : total a L + total e L ≤ B₁ + B₂)
    (h2 : total h L + total e L ≤ B₂)
    (h3 : total f L ≤ 4*B₃)
    (hWhite : K*N + (total u L + B₁ + 3*B₂ + 4*B₃) ≤
      B + (total v L + 2*B₁ + 5*B₂ + 8*B₃) + (8*r+24)*(K+N))
    (hSpin : total u L + B₁ + 3*B₂ + 4*B₃ ≤ B + (K+N)) :
    8*(K*N) ≤ (r+16)*B + (65*r+200)*(K+N) := by
  have hXY := combine L 8 r B₁ B₂ B₃
    (fun j hj => eight j r (lengths j hj).1 (lengths j hj).2) h12 h2 h3
  have := boundary 8 r _ _ _ _ _ _ hWhite hSpin hXY
  grind

#print axioms five
#print axioms seven
#print axioms sixteen
#print axioms lastPair
#print axioms earlyPair
#print axioms throughSix
#print axioms throughEight
#print axioms eight_of_counts

end RunBirths

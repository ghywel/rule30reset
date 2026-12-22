module
public import Ruliology.CellularAutomata.Rule30Prize

/-! Compare any five consecutive single-seed Rule 30 rows to two reference words.
The zero word counts population, and the checkerboard counts mismatches.
A finite state holds the most recent pair on each of four rows. A new pair
of parent letters determines the next pair on all five rows. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FiveRows

open Rule30Jen

abbrev Pair := Bool × Bool
abbrev State := Pair × Pair × Pair × Pair

/-- Mismatch count in a pair measured against 00 or 10. -/
def score (alt : Bool) (p : Pair) : Nat := (xor alt p.1).toNat + p.2.toNat

def advance (u v : Pair) : Pair :=
  (rule u.1 u.2 v.1, rule u.2 v.1 v.2)

def jump (s : State) (p : Pair) : State :=
  let a := advance s.1 p
  let b := advance s.2.1 a
  (p,a,b,advance s.2.2.1 b)

def cost (alt : Bool) (s : State) (p : Pair) : Nat :=
  let x := jump s p
  score alt x.1 + score alt x.2.1 + score alt x.2.2.1 + score alt x.2.2.2 + score alt (advance s.2.2.2 x.2.2.2)

def index (s : State) : Nat :=
  let digit := fun p : Pair => 2*p.1.toNat + p.2.toNat
  digit s.1 + 4*digit s.2.1 + 16*digit s.2.2.1 + 64*digit s.2.2.2

/-- Three finite potentials, packed with five bits per state. -/
def lower (s : State) : Nat := (0x5292a52d2b5a92952d4b4a5084a90a4a5084a94a4a92a42109420e8520e84ad4a4a90a4a5085a94a42929424e94a0e752509529294ad2a4a50852d4a52d4b4a52a4a5095a5094a5095290b529295296a4a5094a90a525084a92a420e7424e9420e7425294250939ce839cc749cc742929424e9420e7525294ad4a4a90a525085a92a4a5085290b529294a96a4a92a42109420e8520e85292a4ad2a4a5085ad4a >>> (5 * index s)) % 32
def upper (s : State) : Nat := (0x6316c6358c6356c5b58c5b14b6316c62d2b5ad6b5b16b4b16b4a9295a92b6358c6316c62d2b62d6c5b16b52d4a52d2a5ad4b6356c6358c62d2b62d6c6358c5358c52d4a62d4c5ad4b6b56d6b14c5318c5ad4b5b16b5b14b5316b52d2a5ad4b5a90a5294a52d4a42d4a425085250a5b16b5ad4b5a90a5a94b6358c5b16b5b14b6316c5b14b6b56d6b14c5b18c5b16b4b16b4a9295a92b6316c6358c62d2b5ad6c >>> (5 * index s)) % 32

def blackUpper (s : State) : Nat := (0x7b9ce7be3074210741f0739ef7c2107bdef73e31739ce83e0f7c20f7421073dee7c2107bdef7be317c2107be3074210841f07be108ca328c6317c6737bdef8c230846307c63183def84651842107c65283def842517c6317c6117be1084631842107c2527bdef8c230846307c6317c20f84631842108425273def73a0f6bdef7bdcf8423184651842108465284210946518ca5184a527b9ce8ca328c63174673 >>> (5 * index s)) % 32

def lo (alt : Bool) (s : State) := if alt then lower s else 0
def hi (alt : Bool) (s : State) := if alt then upper s else blackUpper s
def low (alt : Bool) (n : Nat) := if alt then 4*n+11 else 0
def high (alt : Bool) (n : Nat) := if alt then 6*n+11 else 6*n+19

def tail (alt : Bool) (s : State) : Nat :=
  let v := jump s (true,false)
  let w := jump v (false,false)
  let x := jump w (false,false)
  let y := jump x (false,false)
  cost alt s (true,false) + cost alt v (false,false) + cost alt w (false,false) +
    cost alt x (false,false) + cost alt y (false,false)

set_option maxHeartbeats 3000000 in
private theorem step_table : ∀ alt a b c d e f g h i j : Bool,
    let s : State := ((a,b),(c,d),(e,f),(g,h))
    let p : Pair := (i,j)
    lo alt s + 4*alt.toNat ≤ cost alt s p + lo alt (jump s p) ∧ cost alt s p + hi alt (jump s p) ≤ hi alt s + 6 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem end_table : ∀ alt a b c d e f g h : Bool,
    let s : State := ((a,b),(c,d),(e,f),(g,h))
    lo alt s + 10*alt.toNat ≤ tail alt s ∧ tail alt s ≤ hi alt s + 10*alt.toNat := by
  decide +kernel

/-- Pair n+1 covers offsets 2n and 2n+1 from the left edge.
Pair zero lies outside that edge. -/
def pairAt (t n : Nat) : Pair :=
  (cell t (2*(n:Int)-2-t), cell t (2*(n:Int)-1-t))

def state (t n : Nat) : State :=
  (pairAt t n, pairAt (t+1) n, pairAt (t+2) n, pairAt (t+3) n)

def distance (alt : Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => distance alt t n + score alt (pairAt t (n+1))

/-- The last pair includes one exterior white slot, matching the reference. -/
def rowScore (alt : Bool) (t : Nat) : Nat := distance alt t (t+1)

def band (alt : Bool) (t n : Nat) : Nat :=
  distance alt t n + distance alt (t+1) n + distance alt (t+2) n +
  distance alt (t+3) n + distance alt (t+4) n

private theorem next_pair (t n : Nat) :
    pairAt (t+1) (n+1) = advance (pairAt t n) (pairAt t (n+1)) := by
  simp only [pairAt,advance,cell]
  congr 1 <;> congr 1 <;> congr 1 <;> omega

private theorem step_state (t n : Nat) :
    state t (n+1) = jump (state t n) (pairAt t (n+1)) := by
  simp only [state,jump]
  rw [next_pair (t+2),next_pair (t+1),next_pair t]

private theorem step_cost (alt : Bool) (t n : Nat) :
    band alt t (n+1) = band alt t n + cost alt (state t n) (pairAt t (n+1)) := by
  simp only [band,distance,cost,state,jump]
  rw [next_pair (t+3),next_pair (t+2),next_pair (t+1),next_pair t]
  omega

private theorem left (t : Nat) : pairAt t 0 = (false,false) := by
  unfold pairAt
  rw [cell_eq_false_of_lt t _ (by omega),cell_eq_false_of_lt t _ (by omega)]

private theorem start (t : Nat) : pairAt (t+1) 1 = (true,true) := by
  rw [next_pair t 0,left]
  have h : (pairAt t 1).1 = true := by
    change cell t (2*(1:Int)-2-t) = true
    rw [show 2*(1:Int)-2-t = -(t:Int) by omega,cell_left_edge]
  simp [advance,h,rule]

private theorem empty (t : Nat) (i : Int) (hi : (t:Int) < i) : cell t i = false := by
  induction t generalizing i with
  | zero => simp [cell]; omega
  | succ t ih =>
    rw [cell, ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

private theorem right (t : Nat) : cell t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cell,show (↑(t+1 : Nat) : Int)-1 = t by omega,ih,
        empty t _ (by omega),empty t _ (by omega)]
    rfl

private theorem finish (t : Nat) : pairAt t (t+1) = (true,false) := by
  unfold pairAt
  rw [show 2*(↑(t+1 : Nat) : Int)-2-t = t by omega, right, empty t _ (by omega)]

private theorem exterior {t n : Nat} (hn : t+1 < n) : pairAt t n = (false,false) := by
  unfold pairAt
  rw [empty t _ (by omega),empty t _ (by omega)]

private theorem interior (alt : Bool) (t n : Nat) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    low alt n ≤ band alt t n + lo alt (state t n) ∧ band alt t n + hi alt (state t n) ≤ high alt n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      rw [step_cost,step_state,start]
      have z : band alt (t+1) 0 = 0 := rfl
      have v : state (t+1) 0 =
          ((false,false),(false,false),(false,false),(false,false)) := by
        simp only [state,left]
      rw [z,v]
      cases alt <;> decide +kernel
    have cert (s : State) (p : Pair) :
        lo alt s + 4*alt.toNat ≤ cost alt s p + lo alt (jump s p) ∧ cost alt s p + hi alt (jump s p) ≤ hi alt s + 6 :=
      step_table alt s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1.1 s.2.2.1.2 s.2.2.2.1 s.2.2.2.2 p.1 p.2
    rw [step_cost,step_state]
    have := cert (state t n) (pairAt t (n+1))
    have := ih (by omega)
    cases alt <;> simp only [low,high,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

private theorem complete (alt : Bool) (t : Nat) : band alt t (t+5) = band alt t t + tail alt (state t t) := by
  rw [step_cost alt t (t+4),step_cost alt t (t+3),step_cost alt t (t+2),step_cost alt t (t+1),step_cost alt t t]
  rw [step_state t (t+3),step_state t (t+2),step_state t (t+1),step_state t t]
  rw [finish, exterior (by omega : t+1 < t+2), exterior (by omega : t+1 < t+3),
      exterior (by omega : t+1 < t+4), exterior (by omega : t+1 < t+5)]
  simp only [tail,Nat.add_assoc]

private theorem padded (alt : Bool) (t n : Nat) :
    distance alt t (t+1+n) = rowScore alt t + n * alt.toNat := by
  induction n with
  | zero => simp [rowScore]
  | succ n ih =>
    rw [← Nat.add_assoc,distance,exterior (by omega),ih,Nat.succ_mul]
    cases alt <;> rfl

def fiveScore (alt : Bool) (t : Nat) :=
  rowScore alt t + rowScore alt (t+1) + rowScore alt (t+2) + rowScore alt (t+3) + rowScore alt (t+4)

private theorem align (alt : Bool) (t : Nat) : band alt t (t+5) = fiveScore alt t + 10*alt.toNat := by
  unfold band fiveScore
  rw [padded alt t 4,padded alt (t+1) 3,padded alt (t+2) 2,padded alt (t+3) 1,padded alt (t+4) 0]
  cases alt <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem bound (alt : Bool) (t : Nat) (ht : 1 ≤ t) :
    low alt t ≤ fiveScore alt t ∧ fiveScore alt t ≤ high alt t := by
  have done (s : State) : lo alt s + 10*alt.toNat ≤ tail alt s ∧ tail alt s ≤ hi alt s + 10*alt.toNat :=
    end_table alt s.1.1 s.1.2 s.2.1.1 s.2.1.2 s.2.2.1.1 s.2.2.1.2 s.2.2.2.1 s.2.2.2.2
  have := done (state t t)
  have := interior alt t t ht ht
  have h := complete alt t
  rw [align] at h
  omega

def mismatches := rowScore true
def population := rowScore false
def total := fiveScore true

/-- The mismatch count on the expanding footprint. -/
theorem five (t : Nat) (ht : 1 ≤ t) : 4*t+11 ≤ total t ∧ total t ≤ 6*t+11 :=
  bound true t ht

/-- At most four cells above three fifths of the combined area. -/
theorem black_five (t : Nat) :
    population t + population (t+1) + population (t+2) +
    population (t+3) + population (t+4) ≤ 6*t+19 := by
  by_cases ht : t = 0
  · subst t
    decide +kernel
  exact (bound false t (by omega)).2

/-- The mismatch share across any five successive rows lies between 40% and 60%. -/
theorem two_fifths (t : Nat) :
    2*(10*t+25) ≤ 5*total t ∧ 5*total t < 3*(10*t+25) := by
  by_cases ht : t = 0
  · subst t
    decide +kernel
  have := five t (by omega)
  omega


/-- The first n rows have n² cells. -/
def sumRows (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumRows f n + f n

def triangleBounds (n : Nat) : Prop :=
  5 * sumRows population n ≤ 3 * (n*n) + 4*n + 1 ∧
  2 * (n*n) + n ≤ 5 * sumRows mismatches n + 6 ∧
  5 * sumRows mismatches n + 4*n ≤ 3 * (n*n) + 3

/-- All prefix areas. The three constants are attained at 4, 3 and 4 rows. -/
theorem triangle (n : Nat) : triangleBounds n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 6
    · have base : ∀ n : Fin 6, triangleBounds n := by
        unfold triangleBounds
        decide +kernel
      exact base ⟨n,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ n)
    have hyp := ih k (by omega)
    have bs := black_five k
    have hs := five k (by omega)
    change 4*k+11 ≤ mismatches k + mismatches (k+1) + mismatches (k+2) +
      mismatches (k+3) + mismatches (k+4) ∧
      mismatches k + mismatches (k+1) + mismatches (k+2) +
      mismatches (k+3) + mismatches (k+4) ≤ 6*k+11 at hs
    unfold triangleBounds at hyp ⊢
    have prod : (k+5)*(k+5) = k*k+10*k+25 := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
      omega
    rw [prod]
    simp only [sumRows]
    omega
end Ruliology.CellularAutomata.Rule30FiveRows

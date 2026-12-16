import Signed

/-! A partial sum has left at most one unresolved carry into the centre.
Five adjacent lower digits and one observation suffice to settle it.
Inputs run in order of increasing right depth. -/
namespace PhaseTwo.Guard
open PhaseTwo.Signed Ruliology.CellularAutomata.Rule30Jen

/-- Seven consecutive parent bits. Every alternating word of five
children forces the same final mark for a given phase. -/
theorem last_mark (a b c d e f g : Bool)
    (h1 : rule c b a ≠ rule d c b) (h2 : rule d c b ≠ rule e d c)
    (h3 : rule e d c ≠ rule f e d) (h4 : rule f e d ≠ rule g f e) :
    rule g f e = !hole g f e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> first | rfl | contradiction

/-- Ordinary binary value after complementing alternating places.
The highest of these five places is complemented iff s. -/
def code (s a b c d e : Bool) : Int :=
  bit (xor a s) + 2 * bit (xor b (!s)) + 4 * bit (xor c s) +
    8 * bit (xor d (!s)) + 16 * bit (xor e s)

theorem bounds (s a b c d e : Bool) :
    0 ≤ code s a b c d e ∧ code s a b c d e < 32 ∧
    ((code s a b c d e = 0 ∨ code s a b c d e = 31) →
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧
      code s a b c d e = 31 * bit (xor e s)) := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- With scale u = 2^(n-5), the reader knows a lower bound lo whose
error is strictly less than u. The true scaled integer has five low
digits from the five children and high quotient k. Even a tie at
the next multiple of 32 is settled by the last retained mark. -/
theorem resolve (s a b c d e f g : Bool) (u lo k rem : Int)
    (hu : 0 < u) (hr : 0 ≤ rem) (hr' : rem < u)
    (within :
      let v := 32*k + code s (rule c b a) (rule d c b) (rule e d c) (rule f e d) (rule g f e)
      lo ≤ u*v + rem ∧ u*v + rem < lo+u) :
    k = if lo/u % 32 = 31 then
          (lo/u + 1)/32 - bit (xor (!hole g f e) s)
        else lo/u/32 := by
  let v := 32*k + code s (rule c b a) (rule d c b) (rule e d c) (rule f e d) (rule g f e)
  have lv : lo/u ≤ v := by
    rw [Int.ediv_le_iff_le_mul hu, Int.mul_comm v]
    change lo ≤ u*v+rem ∧ _ at within
    omega
  have rv : v ≤ lo/u+1 := by
    have z : v-1 ≤ lo/u := by
      rw [Int.le_ediv_iff_mul_le hu, Int.mul_comm, Int.mul_sub, Int.mul_one]
      change _ ∧ u*v+rem < lo+u at within
      omega
    omega
  obtain ⟨hl,hh,hx⟩ := bounds s (rule c b a) (rule d c b) (rule e d c) (rule f e d) (rule g f e)
  unfold v at lv rv
  split
  · obtain ⟨h1,h2,h3,h4,h5⟩ := hx (by omega)
    rw [last_mark a b c d e f g h1 h2 h3 h4] at h5
    have hm := last_mark a b c d e f g h1 h2 h3 h4
    rw [hm] at lv rv hl hh
    omega
  · omega

#print axioms last_mark
#print axioms resolve

def neg : Nat → Bool
  | 0 => false
  | i+1 => !neg i

def minimum (m : Nat) := PhaseTwo.Signed.read neg m

theorem signed_power (m : Nat) :
    (-2:Int)^m = 2^m * (1-2*bit (neg m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, neg]
    cases neg m <;> simp [bit] <;> omega

def residue (a : Nat → Bool) (m : Nat) :=
  PhaseTwo.Signed.read a m - minimum m

theorem step (a : Nat → Bool) (m : Nat) :
    residue a (m+1) = residue a m + 2^m * bit (xor (a m) (neg m)) := by
  unfold residue minimum
  rw [PhaseTwo.Signed.read, PhaseTwo.Signed.read, signed_power]
  cases a m <;> cases neg m <;> simp [bit] <;> omega

theorem in_range (a : Nat → Bool) (m : Nat) :
    0 ≤ residue a m ∧ residue a m < 2^m := by
  induction m with
  | zero => exact ⟨Int.le_refl 0, by change (0:Int) < 1; decide⟩
  | succ m ih =>
    rw [step, Int.pow_succ]
    cases xor (a m) (neg m) <;> simp [bit] <;> omega

theorem top5 (a : Nat → Bool) (m : Nat) :
    residue a (m+5) = residue a m + 2^m *
      code (neg m) (a m) (a (m+1)) (a (m+2)) (a (m+3)) (a (m+4)) := by
  rw [step, step, step, step, step]
  simp only [neg, Bool.not_not, code, Int.pow_succ]
  grind

def answer (m : Nat) (upper : Int) (observed : Bool) : Int :=
  let q := (3^(m+5)-2*upper-minimum (m+5))/2^m
  (if q%32 = 31 then (q+1)/32 - bit (xor (!observed) (neg m))
   else q/32) % 2

/-- The actual seed centre at n = m+5, from any upper approximation
to the cumulative correction with doubled error less than 2^m and
the last observation at depth n-1. -/
theorem from_upper (m : Nat) (upper : Int)
    (le : corrections 0 (m+5) ≤ upper)
    (err : 2*(upper-corrections 0 (m+5)) < 2^m) :
    bit (cell (m+5) 0) =
      answer m upper (mark (row (m+4)) (m+4)) := by
  let a := row (m+5)
  let p := row (m+4)
  let k := (1-2*bit (neg (m+5))) * bit (a (m+5))
  obtain ⟨z,hz⟩ := prefix_whole (m+5) (m+5+1)
  have eq : X (m+5) - minimum (m+5) =
      2^m * (32*(k+2*z) + code (neg m) (a m) (a (m+1)) (a (m+2)) (a (m+3)) (a (m+4)))
        + residue a m := by
    rw [PhaseTwo.Signed.read, signed_power] at hz
    have hx := top5 a m
    change PhaseTwo.Signed.read a (m+5) - minimum (m+5) = _ at hx
    have hpow : (2:Int)^(m+5) = 2^m*32 := by rw [Int.pow_add]; rfl
    rw [Int.pow_succ _ (m+5), hpow] at hz
    unfold k
    unfold a at *
    grind
  have x := jump 0 (m+5)
  rw [Nat.zero_add, show X 0 = 1 by rfl, Int.mul_one] at x
  let lo := 3^(m+5)-2*upper-minimum (m+5)
  obtain ⟨hr,hr'⟩ := in_range a m
  have hc : a = child p := next (m+4)
  rw [hc] at eq
  have hd := resolve (neg m) (prev (prev p) m) (prev p m) (p m)
    (p (m+1)) (p (m+2)) (p (m+3)) (p (m+4))
    (2^m) lo (k+2*z) (residue a m) (by omega) hr hr' (by
      dsimp only
      rw [hc]
      simp only [child, prev] at eq ⊢
      unfold lo
      omega)
  have answerEq : answer m upper (mark p (m+4)) = (k+2*z)%2 :=
    congrArg (fun v : Int => v%2) hd.symm
  rw [answerEq]
  have he : cell (m+5) 0 = a (m+5) := by simp [a, row, Ruliology.CellularAutomata.Rule30Diagonals.R]
  rw [he]
  unfold k
  cases a (m+5) <;> cases neg (m+5) <;> simp [bit] <;> omega

#print axioms from_upper
end PhaseTwo.Guard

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
end PhaseTwo.Guard

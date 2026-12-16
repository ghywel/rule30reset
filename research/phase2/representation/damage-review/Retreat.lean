import DamagePyramid

/-! The front sign at every retreat length, and sharpness for finite row pairs.
    W and B retain their labels from the old front throughout one update. -/
namespace DamagePyramid
open Ruliology.CellularAutomata

theorem sign_bit {a b : Nat → Bool} {K n : Nat} (hn : K < n) (hf : Front a b K) :
    0 < read b n - read a n ↔ (b K).toNat = 1 - K%2 := by
  rw [(sign_top hn hf).1]
  have ne := hf.2
  have p := two_pow_pos K
  unfold top
  rcases neg_two_pow K with ⟨e,par⟩ | ⟨e,par⟩ <;>
    cases ha : a K <;> cases hb : b K <;>
    simp [e,par,bit,ha,hb] at ne ⊢ <;> omega

/-- The two signs differ iff the old black copy's new bit and r have opposite parity.
    J + r = K + 1 expresses a retreat of r sites (r=0 for a hold). -/
theorem retreat_sign {w b : Nat → Bool} {K J n r : Nat}
    (h : Front w b K) (hb : b K = true) (after : Front (child w) (child b) J)
    (motion : J+r = K+1) (hn : K < n) :
    (¬ (0 < read (child b) (n+2) - read (child w) (n+2) ↔ 0 < read b n - read w n)) ↔
      (child b J).toNat ≠ r%2 := by
  rw [sign_bit (by omega) after, sign_bit hn h,hb]
  cases child b J <;> simp <;> omega

/-- Depth 1 is the only cell depending on x. From depth 3 to K−1 the
    copies are complementary. Above K they always agree. -/
def pairRow (K : Nat) (black x : Bool) (i : Nat) : Bool :=
  if i = 1 then x else
  decide (i = 0 ∨ i = K+1 ∨ (black = true ∧ i = K) ∨ (black = false ∧ 3 ≤ i ∧ i < K))

theorem same_input (K i : Nat) (x y : Bool) :
    bit (pairRow K true x i) - bit (pairRow K false x i) =
    bit (pairRow K true y i) - bit (pairRow K false y i) := by
  by_cases h : i = 1 <;> simp [pairRow,h]

private theorem old_front (K : Nat) (hk : 4 ≤ K) (x : Bool) :
    Front (pairRow K false x) (pairRow K true x) K := by
  constructor
  · intro i hi
    simp [pairRow,show i ≠ 1 by omega, show i ≠ K by omega,show ¬i<K by omega]
  · simp [pairRow,show K ≠ 1 by omega,show K ≠ 0 by omega]

private theorem new_front (K : Nat) (hk : 4 ≤ K) (x : Bool) :
    Front (child (pairRow K false x)) (child (pairRow K true x)) 3 ∧
    child (pairRow K true x) 3 = x := by
  have b : child (pairRow K true x) 3 = x := by
    cases x <;> simp [child,prev,pairRow,Rule30Jen.rule,show 3 ≠ K by omega,
      show 2 ≠ K by omega,show 3 ≠ K+1 by omega, show 2 ≠ K+1 by omega]
  refine ⟨⟨?_,?_⟩,b⟩
  · intro i hi
    by_cases high : K+2 < i
    · exact child_agree (old_front K hk x).1 i high
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    rw [child_two,child_two]
    simp only [pairRow,Rule30Jen.rule,ite_eq_right (show j+2 ≠ 1 by omega),
      ite_eq_right (show j+1 ≠ 1 by omega),ite_eq_right (show j ≠ 1 by omega)]
    apply Bool.eq_iff_iff.mpr
    simp [Bool.xor]
    grind
  · rw [b]
    cases x <;> simp [child,prev,pairRow,Rule30Jen.rule,show 3 < K by omega,
      show 3 ≠ K+1 by omega, show 2 ≠ K+1 by omega]

/-- Every distance r ≥ 2 admits either sign at the same distance and for
    exactly the same full signed input discrepancy, by varying one common
    bit at spatial distance r+1. These are general pairs of finite rows. -/
theorem both_signs (r : Nat) (hr : 2 ≤ r) (x : Bool) :
    let w := pairRow (r+2) false x
    let b := pairRow (r+2) true x
    Front w b (r+2) ∧ Front (child w) (child b) 3 ∧
      (0 < read (child b) (r+6) - read (child w) (r+6) ↔ x = false) := by
  dsimp only
  have h := new_front (r+2) (by omega) x
  refine ⟨old_front _ (by omega) x,h.1,?_⟩
  rw [sign_bit (by omega) h.1,h.2]
  cases x <;> decide


/-- In fact the remaining mismatch is a single bit. -/
theorem collapse (r : Nat) (hr : 2 ≤ r) (x : Bool) (n : Nat) (hn : 3 < n) :
    let w := pairRow (r+2) false x
    let b := pairRow (r+2) true x
    (∀ j, j ≠ 3 → child w j = child b j) ∧
      read (child b) n - read (child w) n = if x then -8 else 8 := by
  dsimp only
  have f := new_front (r+2) (by omega) x
  have lo (j : Nat) (h : j < 3) :
      pairRow (r+2) true x j = pairRow (r+2) false x j := by
    simp [pairRow,show j ≠ r+2 by omega,show ¬3≤j by omega]
  have low (j : Nat) (h : j < 3) :
      child (pairRow (r+2) false x) j = child (pairRow (r+2) true x) j := by
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp only [child,prev,lo 0 (by decide),lo 1 (by decide),lo 2 (by decide)]
  constructor
  · intro j hj
    rcases Nat.lt_or_gt_of_ne hj with h|h
    · exact low j h
    · exact f.1.1 j h
  · have p := read_agree_split _ _ 3 f.1.1 (n-4)
    rw [show 3+1+(n-4)=n by omega] at p
    rw [p,top,f.2]
    have ne := f.1.2
    rw [f.2] at ne
    have same : read (child (pairRow (r+2) false x)) 3 =
        read (child (pairRow (r+2) true x)) 3 := by
      simp only [read,low 0 (by decide),low 1 (by decide),low 2 (by decide)]
    rw [same,Int.sub_self,Int.zero_add]
    cases h : child (pairRow (r+2) false x) 3 <;> rw [h] at ne <;> cases x <;> first | contradiction | decide

end DamagePyramid

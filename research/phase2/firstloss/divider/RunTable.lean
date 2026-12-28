module
public import WhiteMasks

/-! The five families with a four-letter ending. Low bit = earliest time. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30FirstLossBounds Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30ZeroBoundaryLanes (testBit_pack)
open Rule30RootedWhiteReturns (Column)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def fill (c : Bool) (k v : Nat) : Nat :=
  (v <<< k) ||| (if c then 2^k-1 else 0)

theorem win_pad (c : Bool) (k : Nat) (v : Bits) :
    win (pad c v k) (k+4) 0 = fill c k (win v 4 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [win, testBit_pack, fill,Nat.testBit_or,Nat.testBit_shiftLeft, Nat.zero_add,pad]
  cases c <;> by_cases hi : i < k
  all_goals simp [hi, Nat.testBit_two_pow_sub_one]
  all_goals first | omega | simp [show k ≤ i by omega,show (i-k<4) ↔ i<k+4 by omega]

noncomputable def atEnd (c : Bool) (k v : Nat) : Bool :=
  let b := fun j => (backVecPair (fill c k v) (2*k+j)).1.testBit 0
  (List.range 7).all fun j =>
    [1,4,7].all fun l =>
      !(decide (j+1+l ≤ 8) && !b j &&
        (List.range l).all (fun i => b (j+1+i)) && !b (j+1+l))

theorem end_ok {c : Bool} {k : Nat} {v : Bits} (hk : 2 ≤ k)
    (u : Live (pad c v k) (k+4)) : atEnd c k (win v 4 0) = true := by
  have bit (i : Nat) (hi : i ≤ 8) :
      (backVecPair (fill c k (win v 4 0)) (2*k+i)).1.testBit 0 = tail c v k i := by
    rw [←win_pad]
    exact (backVecPair_spec (pad c v k) (k+3) 0 (2*k+i)).1 _ (by omega)
  have dry := (live_tail c v hk _).mp u
  simp only [atEnd,List.all_eq_true,Bool.not_eq_true',List.mem_range]
  intro j _ l hl
  apply Bool.eq_false_iff.mpr
  simp only [Ne,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,List.mem_range]
  rintro ⟨⟨⟨a,c0⟩,d⟩,e⟩
  simp at hl
  exact dry j l (by omega) ⟨by omega,(bit _ (by omega)).symm.trans c0,
    fun i hi => (bit _ (by omega)).symm.trans (d i hi),(bit _ a).symm.trans e⟩

noncomputable def block (k z : Nat) : Bool :=
  (List.range 16).all fun i => !(atEnd false k i && atEnd true k (i ^^^ z))

/-- k initial differences followed by a four-bit ending beginning with agreement.
Numbers 4, 12, 2, 6, 14 encode 0010, 0011, 0100, 0110, 0111 respectively. -/
def listed (k z : Nat) : Bool :=
  (z == 4 && k%32 == 16) || (z == 12 && k%32 == 24) || (z == 2 && k%16 == 8) ||
  (z == 6 && (k%32 == 15 || k%32 == 17)) || (z == 14 && (k%32 == 9 || k%32 == 23))

set_option maxHeartbeats 12000000 in
theorem table :
    (List.range 32).all (fun i =>
      (List.range 8).all (fun j => block (i+2) (2*j) == listed (i+2) (2*j))) = true := by
  decide +kernel


noncomputable def lastBit (k i j : Nat) (c : Bool) :=
  (backVecPair (fill c k i) (2*k+j)).1.testBit 0

theorem base_table : (List.range 16).all (fun i => [false,true].all (fun c =>
    (List.range 9).all (fun j => lastBit 34 i j c == lastBit 2 i j c))) = true := by
  decide +kernel

theorem base_return (c : Bool) (v : Bits) (j : Nat) (hj : j ≤ 8) :
    tail c v 34 j = tail c v 2 j := by
  have bit (k : Nat) : lastBit k (win v 4 0) j c = tail c v k j := by
    rw [lastBit,←win_pad]
    exact (backVecPair_spec (pad c v k) (k+3) 0 (2*k+j)).1 _ (by omega)
  rw [←bit,←bit]
  have h := List.all_eq_true.mp base_table _ (List.mem_range.mpr (win_lt v 4 0))
  have r := List.all_eq_true.mp h c (by cases c <;> simp)
  exact eq_of_beq (List.all_eq_true.mp r j (List.mem_range.mpr (by omega)))

theorem tail32 (c : Bool) (v : Bits) (k : Nat) (hk : 2 ≤ k)
    (j : Nat) (hj : j ≤ 8) : tail c v (k+32) j = tail c v k j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases ke : k=1
    · subst k; exact base_return c v j hj
    rw [show k+1+32=k+32+1 by omega]
    induction j using Nat.strongRecOn with
    | ind j rec =>
      match j with
      | 0 => rw [tail_zero c v (by omega),tail_zero c v (by omega)]
      | 1 => rw [tail_first c v (by omega),tail_first c v (k:=k) (by omega),ih (by omega) 1 (by omega)]
      | j+2 =>
        rw [tail_step,tail_step c v k j,ih (by omega) _ (by omega),
          rec (j+1) (by omega) (by omega),rec j (by omega) (by omega)]

end Ruliology.CellularAutomata.Rule30WhiteMasks

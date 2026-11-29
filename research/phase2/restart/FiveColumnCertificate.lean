import TightDoubletDeadline

/-! A rank can carry different periodic pair words on different plateaus. -/
namespace PhaseTwo.FiveColumn

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates
open PhaseTwo.GenericStrip PhaseTwo.DoubletCertificate PhaseTwo.RepeatBand

def field (data i : Nat) : Nat := Nat.mod (Nat.shiftRight data (Nat.mul 16 i)) 65536
def lookup (data block i : Nat) : Nat := field data (Nat.add (Nat.mul 8 block) (Nat.mod i 8))

def height (record : Nat) : Nat := Nat.mod record 64
def classOf (record : Nat) : Nat := Nat.mod (Nat.shiftRight record 6) 4
def phase (record : Nat) : Nat := Nat.shiftRight record 8
def classWord (classes c : Nat) : Nat := Nat.mod (Nat.shiftRight classes (Nat.mul 24 c)) 16777216
def period (word : Nat) : Nat := Nat.mod word 16
def reading (word k : Nat) : Nat := Nat.mod (Nat.shiftRight word (Nat.add 4 (Nat.mul 2 k))) 4

def stepFast (r a z : Nat) : Nat :=
  Nat.mod (Nat.xor (Nat.lor (Nat.shiftLeft r 1) a)
    (Nat.lor (Nat.lor r (Nat.shiftRight r 1)) (Nat.shiftLeft z 16))) 131072

theorem stepFast_eq (r : Nat) (a z : Bool) :
    stepFast r a.toNat z.toNat = stripStep 17 a z r := rfl

def allowed (r s : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.land r s) 18) 0 && Nat.beq (Nat.land (Nat.lor r s) 13) 13

theorem allowed_of_avoids {r s : Nat}
    (h : ∀ j : Fin 5, ¬(r.testBit j.val = (18 : Nat).testBit j.val ∧
      s.testBit j.val = (18 : Nat).testBit j.val)) : allowed r s = true := by
  have black : r &&& s &&& 18 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hj : j < 5
    · specialize h ⟨j,hj⟩
      cases e : (18 : Nat).testBit j <;> cases u : r.testBit j <;>
        cases v : s.testBit j <;> simp_all
    · simp [Nat.testBit_lt_two_pow (show 18 < 2^j from
          Nat.lt_of_lt_of_le (by decide : 18 < 2^5) (Nat.pow_le_pow_right (by decide) (by omega)))]
  have white : (r ||| s) &&& 13 = 13 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_or, Nat.testBit_and]
    by_cases hj : j < 5
    · have opp : (13 : Nat).testBit j = !(18 : Nat).testBit j := by
        have bits : ∀ k : Fin 5, (13 : Nat).testBit k.val = !(18 : Nat).testBit k.val := by decide
        exact bits ⟨j,hj⟩
      rw [opp]
      specialize h ⟨j,hj⟩
      cases e : (18 : Nat).testBit j <;> cases u : r.testBit j <;>
        cases v : s.testBit j <;> simp_all
    · simp [Nat.testBit_lt_two_pow (show 13 < 2^j from
          Nat.lt_of_lt_of_le (by decide : 13 < 2^5) (Nat.pow_le_pow_right (by decide) (by omega)))]
  simpa [allowed] using And.intro black white

/-- Only levels listed here can support an edge that keeps its rank. -/
def liveLevel (h : Nat) : Bool := Nat.beq h 30 || Nat.beq h 31 || Nat.beq h 33

def edgeOK (record : Nat → Nat) (classes r a z : Nat) : Bool :=
  let s := stepFast r a z
  if allowed r s then
    let u := record r
    let v := record s
    let p := period (classWord classes (classOf u))
    Nat.ble (height v) (height u) &&
      (Nat.blt (height v) (height u) ||
        (liveLevel (height u) && Nat.beq (classOf v) (classOf u) &&
          Nat.blt (phase u) p && Nat.ble p 9 && 0 < p &&
          Nat.beq (phase v) (Nat.mod (Nat.add (phase u) 1) p) &&
          Nat.beq (Nat.mod r 4) (reading (classWord classes (classOf u)) (phase u))))
  else true

def rowOK (record : Nat → Nat) (classes r : Nat) : Bool :=
  Nat.ble (height (record r)) 53 &&
  edgeOK record classes r 0 0 && edgeOK record classes r 0 1 &&
  edgeOK record classes r 1 0 && edgeOK record classes r 1 1

/- A raw Boolean loop for the prefix and wide row checks. -/
def allBelow (n : Nat) (test : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i rest => test i && rest) n

theorem allBelow_spec {n j : Nat} {test : Nat → Bool} (h : allBelow n test = true) (hj : j<n) :
    test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (test n && allBelow n test) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : j=n
    · simpa [e] using h.1
    · exact ih h.2 (by omega)

theorem rowOK_height {record : Nat → Nat} {classes r : Nat}
    (ok : rowOK record classes r = true) : height (record r) ≤ 53 := by
  simp only [rowOK, Bool.and_eq_true, Nat.ble_eq] at ok
  exact ok.1.1.1.1

theorem rowOK_step {record : Nat → Nat} {classes r : Nat} (a z : Bool)
    (ok : rowOK record classes r = true) : edgeOK record classes r a.toNat z.toNat = true := by
  cases a <;> cases z <;> simp_all [rowOK]

theorem edgeOK_spec {record : Nat → Nat} {classes r next : Nat} (a z : Bool)
    (next_eq : next = stripStep 17 a z r)
    (admits : allowed r next = true) (checked : edgeOK record classes r a.toNat z.toNat = true) :
    let u := record r
    let v := record next
    let w := classWord classes (classOf u)
    height v ≤ height u ∧ (height v = height u →
      liveLevel (height u) = true ∧ classOf v = classOf u ∧
      phase u < period w ∧ period w ≤ 9 ∧ 0 < period w ∧
      phase v = (phase u + 1) % period w ∧ r % 4 = reading w (phase u)) := by
  unfold edgeOK at checked
  simp only [stepFast_eq, ← next_eq, admits, ite_true, Bool.and_eq_true,
    Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at checked
  refine ⟨checked.1, fun flat => ?_⟩
  rcases checked.2 with lower | same
  · omega
  · obtain ⟨⟨⟨⟨⟨⟨h,c⟩,phase_lt⟩,p_le⟩,p_pos⟩,rotate⟩,word⟩ := same
    exact ⟨h,Nat.eq_of_beq_eq_true c,phase_lt,p_le,p_pos,Nat.eq_of_beq_eq_true rotate,
      Nat.eq_of_beq_eq_true word⟩

end PhaseTwo.FiveColumn

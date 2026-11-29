import FiveColumnData

/-! Check the 11-cell prefix filter, then check the wide rank certificate on
the 108 live prefixes with each of their 64 possible eastern extensions. -/
namespace PhaseTwo.FiveColumn

open Ruliology.CellularAutomata Rule30Realization Rule30StripCertificates
open PhaseTwo.GenericStrip PhaseTwo.RepeatBand

private def remaining (r : Nat) := Nat.mod (field prefixRecords r) 32
private def prefixIndex (r : Nat) := Nat.shiftRight (field prefixRecords r) 5
private def listedPrefix (index : Nat) := field livePrefixes index

private def narrowStep (r a z : Nat) : Nat :=
  Nat.mod (Nat.xor (Nat.lor (Nat.shiftLeft r 1) a)
    (Nat.lor (Nat.lor r (Nat.shiftRight r 1)) (Nat.shiftLeft z 10))) 2048

private theorem narrowStep_eq (r : Nat) (a z : Bool) :
    narrowStep r a.toNat z.toNat = stripStep 11 a z r := rfl

private def fall (r a z : Nat) : Bool :=
  let s := narrowStep r a z
  !(allowed r s) || Nat.blt (remaining s) (remaining r)

private def prefixOK (r : Nat) : Bool :=
  Nat.ble (remaining r) 18 &&
  (if Nat.beq (remaining r) 18 then
    Nat.blt (prefixIndex r) 108 && Nat.beq (listedPrefix (prefixIndex r)) r
  else fall r 0 0 && fall r 0 1 && fall r 1 0 && fall r 1 1)

private def narrowCheck : Bool :=
  allBelow 8 (fun b => allBelow 256 (fun j => prefixOK (Nat.add (Nat.mul 256 b) j)))

private def wideCheck : Bool :=
  allBelow 108 (fun j => allBelow 64 (fun s =>
    rowOK record classes (Nat.add (listedPrefix j) (Nat.mul 2048 s))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedNarrow : narrowCheck = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checkedWide : wideCheck = true := by decide +kernel

private theorem prefixOK_of_lt {r : Nat} (hr : r<2048) : prefixOK r = true := by
  have block := allBelow_spec checkedNarrow (by omega : r/256<8)
  have h := allBelow_spec block (Nat.mod_lt r (by decide : 0<256))
  change prefixOK (256*(r/256)+r%256) = true at h
  rwa [Nat.add_comm, Nat.mod_add_div] at h

private theorem stays_live {x : Int → Bool} (i : Int) (t : Nat)
    (valid : ∀ s, t≤s → s<t+18 → ∀ j : Fin 5,
      ¬(evol x s (i+j.val)=(18 : Nat).testBit j.val ∧
        evol x (s+1) (i+j.val)=(18 : Nat).testBit j.val)) :
    remaining (row x 11 t i).val = 18 := by
  let q (s : Nat) := (row x 11 s i).val
  have cap (s : Nat) : remaining (q s) ≤ 18 := by
    have h := prefixOK_of_lt (row x 11 s i).isLt
    simp only [prefixOK,Bool.and_eq_true,Nat.ble_eq] at h
    exact h.1
  have drop (s : Nat) (lo : t≤s) (hi : s<t+18) (short : remaining (q s)<18) :
      remaining (q (s+1))<remaining (q s) := by
    have h := prefixOK_of_lt (row x 11 s i).isLt
    change prefixOK (q s) = true at h
    have ne : Nat.beq (remaining (q s)) 18 = false := by
      cases value : Nat.beq (remaining (q s)) 18 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true value; omega
    simp only [prefixOK,ne,Bool.false_eq_true,ite_false,Bool.and_eq_true,Nat.ble_eq] at h
    have yes : allowed (q s) (q (s+1)) = true := by
      apply allowed_of_avoids
      intro j p
      have room : j.val<11 := by have := j.isLt; omega
      rw [show (q s).testBit j.val=evol x s (i+j.val) from row_bit _ _ _ _ _ room,
        show (q (s+1)).testBit j.val=evol x (s+1) (i+j.val) from row_bit _ _ _ _ _ room] at p
      exact valid s lo hi j p
    let a := evol x s (i-1)
    let z := evol x s (i+11)
    have holds : fall (q s) a.toNat z.toNat = true := by
      cases a <;> cases z <;> simp_all [Bool.toNat]
    have hw : narrowStep (q s) a.toNat z.toNat = q (s+1) :=
      (narrowStep_eq ..).trans (row_step x 11 s i).symm
    simpa only [fall,hw,yes,Bool.not_true,Bool.false_or,Nat.blt_eq] using holds
  by_cases full : remaining (q t)=18
  · exact full
  have descent (k : Nat) (hk : k≤18) : remaining (q (t+k))+k < 18 := by
    induction k with
    | zero => have := cap t; simpa using (show remaining (q t)<18 by omega)
    | succ k ih =>
      have prev := ih (by omega)
      have now := drop (t+k) (by omega) (by omega) (by omega)
      change remaining (q (t+k+1))+(k+1)<18
      omega
  have := descent 18 (by decide)
  omega

private theorem same_prefix (x : Int → Bool) (i : Int) (t : Nat) :
    (row x 17 t i).val % 2048 = (row x 11 t i).val := by
  change ((row x 17 t i).val % 2^11) = _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases small : j<11
  · simp only [small,decide_true,Bool.true_and]
    rw [row_bit _ _ _ _ _ (by omega : j<17),row_bit _ _ _ _ _ small]
  · simp only [small,decide_false,Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (row x 11 t i).isLt
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11≤j)))).symm

theorem checkedPhysicalRow {x : Int → Bool} (i : Int) (t : Nat)
    (valid : ∀ s, t≤s → s<t+18 → ∀ j : Fin 5,
      ¬(evol x s (i+j.val)=(18 : Nat).testBit j.val ∧
        evol x (s+1) (i+j.val)=(18 : Nat).testBit j.val)) :
    rowOK record classes (row x 17 t i).val = true := by
  let a := (row x 11 t i).val
  let r := (row x 17 t i).val
  have live : remaining a = 18 := stays_live i t valid
  have h := prefixOK_of_lt (row x 11 t i).isLt
  change prefixOK a = true at h
  have eq18 : Nat.beq (remaining a) 18 = true := by rw [live]; rfl
  simp only [prefixOK,eq18,ite_true,Bool.and_eq_true,Nat.blt_eq] at h
  have index : prefixIndex a < 108 := h.2.1
  have lower : listedPrefix (prefixIndex a) = r%2048 :=
    (Nat.eq_of_beq_eq_true h.2.2).trans (same_prefix x i t).symm
  have upper : r/2048<64 := by have := (row x 17 t i).isLt; dsimp [r]; omega
  have wide := checkedWide
  unfold wideCheck at wide
  have block := allBelow_spec wide index
  have part := allBelow_spec block upper
  change rowOK record classes (listedPrefix (prefixIndex a) + 2048*(r/2048)) = true at part
  rwa [lower,Nat.mod_add_div] at part

end PhaseTwo.FiveColumn

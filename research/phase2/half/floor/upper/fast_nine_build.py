"""Render combined R458 + R459 Rule30BulkLowerDensity.lean with fast kernel check for nine_window_price.

Replaces the slow lookup / repeated stripStep check in ../caps/build.py for the unrestricted
262,144-patch `nine_window_price` theorem with:
  1. 4096-entry packed Nat chunks (`vNine` 12-bit, `hNine` 13-bit) with binary `Nat.blt` tree,
  2. shared `gl0/gl1` and `gr0/gr1` edge lookups per `r` (9 lookups instead of 13 per 4 patches),
  3. 65,536-bit `nineGoodRMask` fast-path (skips the 104-entry `nineInBoth` tree on 99.84% of `r`),
  4. zero-typeclass `checkRangeNine` split into 32 blocks of 2048 (`by decide +kernel`).

Produces the exact same public theorem statements as `../caps/build.py` (`nine_window_price`,
`nine_window_balance`, `bulk_lower_no_nine_whites`, `cap5/7/8/9_stability`, `wave38_attains`,
`paired_columns_*`, `settled_strip_bulk_lower`) while cutting `nine_window_price` replay from
~241 s down to ~23 s compile / ~19 s `leanchecker` (~80.5 s / ~76.9 s for the entire combined file).
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CAPS = HERE.parent / "caps"
sys.path.insert(0, str(CAPS))

import build as bd  # type: ignore
import check as ck  # type: ignore
import price as pr  # type: ignore


def pack_table(vals, bits, chunk):
    return [
        sum(val << (i * bits) for i, val in enumerate(vals[s : s + chunk]))
        for s in range(0, len(vals), chunk)
    ]


def tree_expr(chunks, var, lo, hi):
    if hi - lo == 1:
        return f"0x{chunks[lo]:x}"
    mid = (lo + hi) // 2
    return (
        f"(match Nat.blt {var} {mid} with "
        f"| true => {tree_expr(chunks, var, lo, mid)} "
        f"| false => {tree_expr(chunks, var, mid, hi)})"
    )


def id_tree(arr, var="x"):
    if len(arr) == 1:
        return f"(Nat.beq {var} {arr[0]})"
    m = len(arr) // 2
    return (
        f"(match Nat.blt {var} {arr[m]} with "
        f"| true => {id_tree(arr[:m], var)} "
        f"| false => {id_tree(arr[m:], var)})"
    )


def render_fast():
    src_caps = bd.render(linear=False, caps_only=False)
    toks = list(map(int, (CAPS / "nine.txt").read_text().split()))
    v = toks[2 : 2 + 65536]
    h = toks[2 + 65536 : 2 + 65536 + 131072]
    assert len(v) == 65536 and len(h) == 131072
    assert max(v) <= 3734 < 4096 and max(h) <= 4890 < 8192

    good_pairs = pr.dictionary()
    good_ids = sorted(ck.edge(r, s) for r, s in good_pairs)
    good_rs = sorted({ck.num(r) for r, _ in good_pairs})
    assert len(good_ids) == 104 and len(good_rs) == 104
    good_r_mask = sum(1 << r for r in good_rs)

    vc = pack_table(v, 12, 4096)
    hc = pack_table(h, 13, 4096)

    s_idx = src_caps.index("private def vertical")
    e_idx = src_caps.index("private def vert5", src_caps.index("theorem nine_window_price"))

    blocks_lean = "\n".join(
        f"private theorem nineBlk_{b} : checkRangeNine {b * 2048} 2048 = true := by decide +kernel"
        for b in range(32)
    )
    match_lean = "\n".join(
        f"  | {b}, _ => exact checkRangeNine_sound nineBlk_{b} (r % 2048) hmod"
        for b in range(32)
    )

    fast_block = f"""private def verticalChunk (i : Nat) : Nat :=
  {tree_expr(vc, 'i', 0, len(vc))}

private def horizontalChunk (i : Nat) : Nat :=
  {tree_expr(hc, 'i', 0, len(hc))}

private def vNine (r : Nat) : Nat :=
  Nat.land (Nat.shiftRight (verticalChunk (Nat.shiftRight r 12)) (Nat.mul (Nat.land r 4095) 12)) 4095

private def hNine (e : Nat) : Nat :=
  Nat.land (Nat.shiftRight (horizontalChunk (Nat.shiftRight e 12)) (Nat.mul (Nat.land e 4095) 13)) 8191

def nineGoodRMask : Nat :=
  0x{good_r_mask:x}

def nineInBoth (x : Nat) : Bool :=
  {id_tree(good_ids, 'x')}

/-- A unit for each patch outside the two waves (`ether7` and `wave38`). -/
def outsideBoth (r s : Nat) : Nat :=
  match Nat.beq (Nat.land (Nat.shiftRight nineGoodRMask r) 1) 0 with
  | true => 1
  | false =>
    match nineInBoth (Nat.add (Nat.add (Nat.shiftLeft r 2) (Nat.shiftLeft (Nat.shiftRight s 15) 1)) (Nat.land s 1)) with
    | true => 0
    | false => 1

/-- A credit of 2160 for a patch starting with nine whites. -/
def nineCredit (r _s : Nat) : Nat := if r % 512 = 0 then 2160 else 0

private def step16Fast (a z r : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.lor (Nat.shiftLeft r 1) a)
                    (Nat.lor (Nat.lor r (Nat.shiftRight r 1)) z)) 65535

private def edge15Fast (r s : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft r 2) (Nat.shiftLeft (Nat.shiftRight s 14) 1)) (Nat.land s 1)

private def andB (a b : Bool) : Bool :=
  match a with | false => false | true => b

private theorem andB_eq_true {{a b : Bool}} (h : andB a b = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

private def checkPatchFast (base rhs0 gl gr s cost : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add base cost) gl) (Nat.add (Nat.add rhs0 (vNine s)) gr)

private def checkOneNine (r : Nat) : Bool :=
  let vr := vNine r
  let base := Nat.add 780 vr
  let rhs0 := Nat.add (Nat.mul 1680 (Nat.land r 1))
    (match Nat.beq (Nat.land r 511) 0 with | true => 2160 | false => 0)
  let s00 := step16Fast 0 0 r
  let s01 := step16Fast 0 32768 r
  let s10 := step16Fast 1 0 r
  let s11 := step16Fast 1 32768 r
  let rLo := Nat.land r 32767
  let rHi := Nat.shiftRight r 1
  let gl0 := hNine (edge15Fast rLo (Nat.land s00 32767))
  let gl1 := hNine (edge15Fast rLo (Nat.land s10 32767))
  let gr0 := hNine (edge15Fast rHi (Nat.shiftRight s00 1))
  let gr1 := hNine (edge15Fast rHi (Nat.shiftRight s01 1))
  andB (Nat.ble vr 3734) (andB (Nat.ble gr0 4890) (andB (Nat.ble gr1 4890) (
    match Nat.beq (Nat.land (Nat.shiftRight nineGoodRMask r) 1) 0 with
    | true =>
      let b1 := Nat.add base 1
      andB (Nat.ble (Nat.add b1 gl0) (Nat.add (Nat.add rhs0 (vNine s00)) gr0))
      (andB (Nat.ble (Nat.add b1 gl0) (Nat.add (Nat.add rhs0 (vNine s01)) gr1))
      (andB (Nat.ble (Nat.add b1 gl1) (Nat.add (Nat.add rhs0 (vNine s10)) gr0))
            (Nat.ble (Nat.add b1 gl1) (Nat.add (Nat.add rhs0 (vNine s11)) gr1))))
    | false =>
      let rSh := Nat.shiftLeft r 2
      let c00 := match nineInBoth (Nat.add (Nat.add rSh (Nat.shiftLeft (Nat.shiftRight s00 15) 1)) (Nat.land s00 1)) with | true => 0 | false => 1
      let c01 := match nineInBoth (Nat.add (Nat.add rSh (Nat.shiftLeft (Nat.shiftRight s01 15) 1)) (Nat.land s01 1)) with | true => 0 | false => 1
      let c10 := match nineInBoth (Nat.add (Nat.add rSh (Nat.shiftLeft (Nat.shiftRight s10 15) 1)) (Nat.land s10 1)) with | true => 0 | false => 1
      let c11 := match nineInBoth (Nat.add (Nat.add rSh (Nat.shiftLeft (Nat.shiftRight s11 15) 1)) (Nat.land s11 1)) with | true => 0 | false => 1
      andB (checkPatchFast base rhs0 gl0 gr0 s00 c00)
      (andB (checkPatchFast base rhs0 gl0 gr1 s01 c01)
      (andB (checkPatchFast base rhs0 gl1 gr0 s10 c10)
            (checkPatchFast base rhs0 gl1 gr1 s11 c11))))))

private def checkRangeNine (s : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => match checkOneNine (Nat.add s n) with | true => checkRangeNine s n | false => false

private theorem checkRangeNine_sound {{s n : Nat}} (h : checkRangeNine s n = true)
    (k : Nat) (hk : k < n) : checkOneNine (s + k) = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold checkRangeNine at h
    cases hc : checkOneNine (s + m)
    · simp [hc] at h
    · simp [hc] at h
      by_cases hkm : k = m
      · subst hkm; exact hc
      · exact ih h (by omega)

{blocks_lean}

private theorem checkOneNine_all (r : Nat) (hr : r < 65536) : checkOneNine r = true := by
  have hdiv : r / 2048 < 32 := by omega
  have hmod : r % 2048 < 2048 := Nat.mod_lt r (by decide)
  have hrec : r / 2048 * 2048 + r % 2048 = r := by omega
  rw [← hrec]
  match r / 2048, hdiv with
{match_lean}
  | _ + 32, h => omega

private theorem nat_land_eq_mod (x k : Nat) : Nat.land x (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem step16Fast_eq (a z : Bool) (r : Nat) :
    step16Fast a.toNat (if z then 32768 else 0) r = stripStep 16 a z r := by
  change (((r <<< 1) ||| a.toNat) ^^^ (r ||| (r >>> 1) ||| (if z then 32768 else 0))) &&& 65535 =
    stripStep 16 a z r
  unfold stripStep
  have hmod : ∀ n, n &&& 65535 = n % 2 ^ 16 := fun n => nat_land_eq_mod n 16
  rw [hmod]
  cases z <;> rfl

private theorem step16Fast_lt (a z r : Nat) : step16Fast a z r < 65536 := by
  unfold step16Fast
  have hmod : ∀ n, Nat.land n 65535 = n % 2 ^ 16 := fun n => nat_land_eq_mod n 16
  rw [hmod]
  exact Nat.mod_lt _ (by decide)

private theorem step16Fast_lo_indep (a r : Nat) :
    Nat.land (step16Fast a 32768 r) 32767 = Nat.land (step16Fast a 0 r) 32767 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((((r <<< 1) ||| a) ^^^ (r ||| (r >>> 1) ||| 32768)) &&& 65535) &&& 32767).testBit i =
         (((((r <<< 1) ||| a) ^^^ (r ||| (r >>> 1) ||| 0)) &&& 65535) &&& 32767).testBit i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
  by_cases hi : i < 15
  · have h32768 : (32768 : Nat).testBit i = false := by
      have : (32768 : Nat) = 2 ^ 15 := rfl
      rw [this, Nat.testBit_two_pow]; simp [Nat.ne_of_gt hi]
    simp [h32768]
  · have h32767 : (32767 : Nat).testBit i = false := by
      have : (32767 : Nat) < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 32767 < 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.testBit_lt_two_pow this
    simp [h32767]

private theorem step16Fast_hi_indep (z r : Nat) :
    Nat.shiftRight (step16Fast 1 z r) 1 = Nat.shiftRight (step16Fast 0 z r) 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((((((r <<< 1) ||| 1) ^^^ (r ||| (r >>> 1) ||| z)) &&& 65535) >>> 1).testBit i) =
         ((((((r <<< 1) ||| 0) ^^^ (r ||| (r >>> 1) ||| z)) &&& 65535) >>> 1).testBit i)
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or]
  have h1 : (1 : Nat).testBit (1 + i) = false := by
    have : (1 : Nat) < 2 ^ (1 + i) := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.testBit_lt_two_pow this
  simp [h1]

private theorem edge15Fast_eq (r s : Nat) : edge15Fast r s = edgeIndex 15 r s := by
  unfold edge15Fast edgeIndex
  have h1 : Nat.land s 1 = s % 2 := nat_land_eq_mod s 1
  rw [h1]
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem checkOneNine_vr_le (r : Nat) (hr : r < 65536) : vNine r ≤ 3734 := by
  have h := checkOneNine_all r hr
  unfold checkOneNine at h
  exact Nat.le_of_ble_eq_true (andB_eq_true h).1

private theorem validboth_ok (r : Fin (2 ^ 16)) (_ : true = true) (a z : Bool) (_ : true = true) :
    vNine (stripStep 16 a z r.val) ≤ 3734 ∧
    hNine (edgeIndex 15 (r.val / 2) (stripStep 16 a z r.val / 2)) ≤ 4890 ∧
    780 + outsideBoth r.val (stripStep 16 a z r.val) + vNine r.val +
      hNine (edgeIndex 15 (r.val % 2 ^ 15) (stripStep 16 a z r.val % 2 ^ 15)) ≤
      1680 * (r.val % 2) + nineCredit r.val (stripStep 16 a z r.val) +
      vNine (stripStep 16 a z r.val) +
      hNine (edgeIndex 15 (r.val / 2) (stripStep 16 a z r.val / 2)) := by
  have hlt : stripStep 16 a z r.val < 65536 := by
    rw [← step16Fast_eq]; exact step16Fast_lt _ _ _
  have hvr_s : vNine (stripStep 16 a z r.val) ≤ 3734 := checkOneNine_vr_le _ hlt
  have h := checkOneNine_all r.val r.isLt
  unfold checkOneNine at h
  have h1 := andB_eq_true h
  have h2 := andB_eq_true h1.2
  have h3 := andB_eq_true h2.2
  have hgr0_le : hNine (edge15Fast (Nat.shiftRight r.val 1) (Nat.shiftRight (step16Fast 0 0 r.val) 1)) ≤ 4890 :=
    Nat.le_of_ble_eq_true h2.1
  have hgr1_le : hNine (edge15Fast (Nat.shiftRight r.val 1) (Nat.shiftRight (step16Fast 0 32768 r.val) 1)) ≤ 4890 :=
    Nat.le_of_ble_eq_true h3.1
  have hbit : Nat.land r.val 1 = r.val % 2 := nat_land_eq_mod r.val 1
  have h511 : Nat.land r.val 511 = r.val % 512 := nat_land_eq_mod r.val 9
  have h32767 : ∀ x, Nat.land x 32767 = x % 2 ^ 15 := fun x => nat_land_eq_mod x 15
  have hsr1 : ∀ x, Nat.shiftRight x 1 = x / 2 := fun x => Nat.shiftRight_eq_div_pow x 1
  have hcred : (match Nat.beq (Nat.land r.val 511) 0 with | true => 2160 | false => 0) =
      nineCredit r.val (stripStep 16 a z r.val) := by
    unfold nineCredit; rw [h511]; cases h5 : Nat.beq (r.val % 512) 0
    · have : r.val % 512 ≠ 0 := by intro heq; simp [heq] at h5
      simp [this]
    · have : r.val % 512 = 0 := Nat.eq_of_beq_eq_true h5
      simp [this]
  have hs_eq : stripStep 16 a z r.val = step16Fast a.toNat (if z then 32768 else 0) r.val :=
    (step16Fast_eq a z r.val).symm
  have hgl_eq : hNine (edgeIndex 15 (r.val % 2 ^ 15) (stripStep 16 a z r.val % 2 ^ 15)) =
      if a then hNine (edge15Fast (Nat.land r.val 32767) (Nat.land (step16Fast 1 0 r.val) 32767))
           else hNine (edge15Fast (Nat.land r.val 32767) (Nat.land (step16Fast 0 0 r.val) 32767)) := by
    rw [hs_eq, ← edge15Fast_eq, ← h32767, ← h32767]
    cases a <;> cases z
    · rfl
    · change hNine (edge15Fast _ (Nat.land (step16Fast 0 32768 r.val) 32767)) = _; rw [step16Fast_lo_indep]; rfl
    · rfl
    · change hNine (edge15Fast _ (Nat.land (step16Fast 1 32768 r.val) 32767)) = _; rw [step16Fast_lo_indep]; rfl
  have hgr_eq : hNine (edgeIndex 15 (r.val / 2) (stripStep 16 a z r.val / 2)) =
      if z then hNine (edge15Fast (Nat.shiftRight r.val 1) (Nat.shiftRight (step16Fast 0 32768 r.val) 1))
           else hNine (edge15Fast (Nat.shiftRight r.val 1) (Nat.shiftRight (step16Fast 0 0 r.val) 1)) := by
    rw [hs_eq, ← edge15Fast_eq, ← hsr1, ← hsr1]
    cases a <;> cases z
    · rfl
    · rfl
    · change hNine (edge15Fast _ (Nat.shiftRight (step16Fast 1 0 r.val) 1)) = _; rw [step16Fast_hi_indep]; rfl
    · change hNine (edge15Fast _ (Nat.shiftRight (step16Fast 1 32768 r.val) 1)) = _; rw [step16Fast_hi_indep]; rfl
  have hgr_le : hNine (edgeIndex 15 (r.val / 2) (stripStep 16 a z r.val / 2)) ≤ 4890 := by
    rw [hgr_eq]; cases z <;> assumption
  refine ⟨hvr_s, hgr_le, ?_⟩
  rw [hgl_eq, hgr_eq, ← hbit, ← hcred]
  have hbody := h3.2
  cases hrm : Nat.beq (Nat.land (Nat.shiftRight nineGoodRMask r.val) 1) 0
  · rw [hrm] at hbody
    dsimp only at hbody
    have p1 := andB_eq_true hbody
    have p2 := andB_eq_true p1.2
    have p3 := andB_eq_true p2.2
    have hout : outsideBoth r.val (stripStep 16 a z r.val) =
        match nineInBoth (Nat.add (Nat.add (Nat.shiftLeft r.val 2)
          (Nat.shiftLeft (Nat.shiftRight (stripStep 16 a z r.val) 15) 1))
          (Nat.land (stripStep 16 a z r.val) 1)) with | true => 0 | false => 1 := by
      unfold outsideBoth; rw [hrm]; rfl
    rw [hout, hs_eq]
    cases a <;> cases z
    · rw [Nat.add_right_comm 780 _ (vNine r.val)]; exact Nat.le_of_ble_eq_true p1.1
    · rw [Nat.add_right_comm 780 _ (vNine r.val)]; exact Nat.le_of_ble_eq_true p2.1
    · rw [Nat.add_right_comm 780 _ (vNine r.val)]; exact Nat.le_of_ble_eq_true p3.1
    · rw [Nat.add_right_comm 780 _ (vNine r.val)]; exact Nat.le_of_ble_eq_true p3.2
  · rw [hrm] at hbody
    dsimp only at hbody
    have p1 := andB_eq_true hbody
    have p2 := andB_eq_true p1.2
    have p3 := andB_eq_true p2.2
    have hout : outsideBoth r.val (stripStep 16 a z r.val) = 1 := by
      unfold outsideBoth; rw [hrm]
    rw [hout, hs_eq]
    cases a <;> cases z
    · rw [Nat.add_right_comm 780 1 (vNine r.val)]; exact Nat.le_of_ble_eq_true p1.1
    · rw [Nat.add_right_comm 780 1 (vNine r.val)]; exact Nat.le_of_ble_eq_true p2.1
    · rw [Nat.add_right_comm 780 1 (vNine r.val)]; exact Nat.le_of_ble_eq_true p3.1
    · rw [Nat.add_right_comm 780 1 (vNine r.val)]; exact Nat.le_of_ble_eq_true p3.2

/-- Every evolution, no cap. Count a nine-white window at every possible starting site. -/
theorem nine_window_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    780 * (K * N) + patchCost 15 outsideBoth x p S K N ≤
      1680 * pooled x p S K N + patchCost 15 nineCredit x p S K N + 3734 * K + 4890 * N :=
  patch_bound_with_cost 15 780 1680 3734 4890 outsideBoth nineCredit (fun _ => true)
    vNine (fun r s => hNine (edgeIndex 15 r s))
    validboth_ok x p S K N (fun _ _ _ _ => rfl)

"""
    return src_caps[:s_idx] + fast_block + src_caps[e_idx:]


if __name__ == "__main__":
    sys.stdout.write(render_fast())

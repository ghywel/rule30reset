/-- `bpack` assembled by repeated halving. -/
private noncomputable def halvingPack (d : Nat) : (Nat → Bool) → Nat → Nat :=
  Nat.rec (motive := fun _ => (Nat → Bool) → Nat → Nat) bpack
    (fun _ ih f n => ih f (n / 2) ||| (ih (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))) d

private theorem halvingPack_eq (d : Nat) :
    ∀ (f : Nat → Bool) (n : Nat), halvingPack d f n = bpack f n := by
  induction d with
  | zero => intro f n; rfl
  | succ d ih =>
    intro f n
    change halvingPack d f (n / 2) ||| (halvingPack d (fun i => f (n / 2 + i)) (n - n / 2) <<< (n / 2))
      = bpack f n
    rw [ih, ih]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, testBit_bpack, Nat.testBit_shiftLeft, testBit_bpack, testBit_bpack]
    by_cases hj : j < n / 2
    · simp [hj, show j < n by omega, show ¬ (n / 2 ≤ j) by omega]
    · have h1 : n / 2 ≤ j := by omega
      have h2 : n / 2 + (j - n / 2) = j := by omega
      by_cases hjn : j < n
      · have h3 : j - n / 2 < n - n / 2 := by omega
        simp [hj, h1, h2, h3, hjn]
      · have h3 : ¬ (j - n / 2 < n - n / 2) := by omega
        simp [hj, h1, h2, h3, hjn]

/-- `runPlanesNat` with its first plane packed by halving. -/
private noncomputable def halvingPlanes (R k : Nat) : Nat :=
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let allB := onesMask B
  let init1 := halvingPack 16 (fun idx => (idx % nw).testBit (idx / nw)) B
  Nat.rec (motive := fun _ => Nat) (init1 <<< B) (fun _ st => stepPlanesNat nw B allB st) k

private theorem halvingPlanes_eq : @halvingPlanes = @runPlanesNat := by
  funext R k
  simp only [halvingPlanes, runPlanesNat, halvingPack_eq]

/-- `pairedGapExclude` with `halvingPlanes`. -/
private noncomputable def shallowExclude (K r1 r2 p0 e0 : Nat) : Bool :=
  decide (3 ≤ K) && decide (K ≤ 26) && decide (e0 ≤ p0) &&
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (matPow2Nat m M p0) (matPow2Nat m M (p0 + 1)) &&
    natAll (p0 + 1) (fun e =>
      decide (e < e0) ||
        natAll m (fun i =>
          let idx := listGetD P2 i
          let swapped := (idx % s) * s + (idx / s)
          natAll m (fun j =>
            !(Nat.beq (listGetD P2 j) swapped) ||
              !((matPow2Nat m M e).testBit (i * m + j)))))

private theorem shallowExclude_eq : @shallowExclude = @pairedGapExclude := by
  funext K r1 r2 p0 e0
  unfold shallowExclude pairedGapExclude
  rw [halvingPlanes_eq]

/-- The stages of `shallowExclude`, each evaluated at the top level. -/
private noncomputable def gapStages (K r1 r2 : Nat) : Bool :=
  let R := (K - 1) / 2
  let nw := 2 ^ (R + 1)
  let B := (R + 1) * nw
  let st := halvingPlanes R (K - 1)
  let allW := onesMask nw
  let okMask := allW ^^^ ((st >>> B) % (1 <<< nw))
  let emitMask := st % (1 <<< nw)
  let live1 := prune1 R okMask r1
  let S1 := filterMask live1.testBit (2 ^ R)
  let s := listLen S1
  let posMap := buildPosMap live1 S1 (2 ^ R)
  let live2 := prune2 R okMask emitMask live1 s posMap S1 r2
  let P2 := filterMask live2.testBit (s * s)
  let m := listLen P2
  let M := mkMatNat m (hasMatEdge R okMask emitMask s S1 P2)
  Nat.beq (st % 3) (st % 3) && Nat.beq (live1 % 3) (live1 % 3) && Nat.beq s s &&
    Nat.beq (posMap % 3) (posMap % 3) && Nat.beq (live2 % 3) (live2 % 3) && Nat.beq m m &&
    Nat.beq (M % 3) (M % 3)

private theorem exclude_of_staged {K r1 r2 p0 e0 : Nat}
    (h : (gapStages K r1 r2 && shallowExclude K r1 r2 p0 e0) = true) :
    pairedGapExclude K r1 r2 p0 e0 = true := by
  rw [← shallowExclude_eq]
  exact (Bool.and_eq_true _ _ ▸ h).2

set_option maxRecDepth 250000
set_option maxHeartbeats 3200000
set_option Elab.async false

private theorem gap24 : pairedGapExclude 24 12 5 0 0 = true := exclude_of_staged (by decide +kernel)
private theorem gap26 : pairedGapExclude 26 10 2 2 0 = true := exclude_of_staged (by decide +kernel)

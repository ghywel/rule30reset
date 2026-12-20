module
public import EntryResidual

/-!
A finite deadline on the exterior test. Two markers (001 or 010)
cannot occur strictly before the last tick of a false passing interval.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FalseLimit
open Rule30Jen Rule30EntryResidual

def Marker (a : Nat → Bool) (t : Nat) : Prop :=
  a t = false ∧ a (t+1) ≠ a (t+2)

-- Bitsets of allowable tags after one marker (closed under later steps),
-- just after two markers, and one and two steps later. The final set
-- admits no transition. The kernel checks inclusions, so the masks
-- need no trust in how they were found.
private def seen : Nat := 17685899554872889328
private def twice : Nat := 6917571223010412128
private def penult : Nat := 5787126208371097760
private def dead : Nat := 16492674420720

private def tag (a b d u e f : Bool) : Nat :=
  a.toNat + b.toNat*2 + d.toNat*4 + u.toNat*8 + e.toNat*16 + f.toNat*32

private def advance (x y : Nat) (m : Prop) : Prop :=
  ((seen.testBit x = true ∨ m) → seen.testBit y = true) ∧
  (seen.testBit x = true → m → twice.testBit y = true) ∧
  (twice.testBit x = true → penult.testBit y = true) ∧
  (penult.testBit x = true → dead.testBit y = true) ∧
  dead.testBit x = false

-- The current tag stores two trial colours a,b, two errors d,u and
-- sites +1,+2, here e,f. Guess the third colour c, next error v and
-- site +3, g, independently. Pass and no-triple prune the guesses.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
private theorem table : ∀ a b d u e f c v g : Bool,
    (d = true ∨ u = true) → d = (u ^^ (e && v)) →
    (a = true → b = true → c = false) →
    advance (tag a b d u e f)
      (tag b c u v ((a ^^ d) ^^ (e || f)) (e ^^ (f || g)))
      (a = false ∧ b ≠ c) := by
  unfold advance
  decide +kernel

private def state (a : Nat → Bool) (i : Nat) :=
  tag (a i) (a (i+1)) (miss a i) (miss a (i+1)) (cell i 1) (cell i 2)

private theorem noErr {a : Nat → Bool} {t : Nat}
    (h : miss a t ≠ true) : cell t 0 = a t := by
  unfold miss at h
  cases z : cell t 0 <;> cases w : a t <;> simp_all

private theorem transfer {a : Nat → Bool} {s n : Nat}
    (wrong : cell s 0 ≠ a s)
    (pass : ∀ i, s ≤ i → i < s+n → Pass a i)
    (short : ∀ i ≥ s, a i = true → a (i+1) = true → a (i+2) = false)
    (i : Nat) (lo : s ≤ i) (hi : i < s+n) :
    advance (state a i) (state a (i+1)) (Marker a i) := by
  have nz : miss a i = true ∨ miss a (i+1) = true := by
    by_cases h : miss a i = true
    · exact .inl h
    by_cases k : miss a (i+1) = true
    · exact .inr k
    exact False.elim (wrong (close lo (fun j l u => pass j l (by omega)) (noErr h) (noErr k)))
  have t := table (a i) (a (i+1)) (miss a i) (miss a (i+1)) (cell i 1) (cell i 2)
    (a (i+2)) (miss a (i+2)) (cell i 3) nz ((pass_iff a i).mp (pass i lo hi)) (short i lo)
  have eq : (a i ^^ miss a i) = cell i 0 := by
    unfold miss
    cases a i <;> cases cell i 0 <;> rfl
  rw [eq] at t
  exact t

/-- In n consecutive passes starting wrong, two distinct markers cannot both
end strictly before the last tested tick. -/
theorem marker_unique {a : Nat → Bool} {s n i j : Nat}
    (wrong : cell s 0 ≠ a s)
    (pass : ∀ t, s ≤ t → t < s+n → Pass a t)
    (short : ∀ t ≥ s, a t = true → a (t+1) = true → a (t+2) = false)
    (lo : s ≤ i) (lt : i < j) (hi : j+3 < s+n)
    (m : Marker a i) (r : Marker a j) : False := by
  have step := transfer wrong pass short
  have carry (k : Nat) (high : i+1+k ≤ j) :
      seen.testBit (state a (i+1+k)) = true := by
    induction k with
    | zero => exact (step i lo (by omega)).1 (.inr m)
    | succ t ih => exact (step (i+1+t) (by omega) (by omega)).1 (.inl (ih (by omega)))
  have hit := carry (j-(i+1)) (by omega)
  rw [show i+1+(j-(i+1)) = j by omega] at hit
  have b := (step j (by omega) (by omega)).2.1 hit r
  have p := (step (j+1) (by omega) (by omega)).2.2.1 b
  have d := (step (j+2) (by omega) (by omega)).2.2.2.1 p
  exact Bool.noConfusion (d.symm.trans (step (j+3) (by omega) hi).2.2.2.2)

/-- A p-periodic trial with a cyclic occurrence of 001 or 010, avoiding
111, can pass at most 2p+2 times from a wrong tick. -/
theorem false_limit {a : Nat → Bool} {s n p : Nat} (pos : 0 < p)
    (period : ∀ t ≥ s, a (t+p) = a t)
    (short : ∀ t ≥ s, a t = true → a (t+1) = true → a (t+2) = false)
    (mark : ∃ i, s ≤ i ∧ i < s+p ∧ Marker a i)
    (wrong : cell s 0 ≠ a s)
    (pass : ∀ t, s ≤ t → t < s+n → Pass a t) :
    n ≤ 2*p+2 := by
  obtain ⟨i,lo,hi,m⟩ := mark
  have next : Marker a (i+p) := by
    unfold Marker
    rw [show i+p+1=i+1+p by omega, show i+p+2=i+2+p by omega,
        period i lo, period (i+1) (by omega), period (i+2) (by omega)]
    exact m
  apply Nat.le_of_not_gt
  intro h
  exact marker_unique wrong pass short lo (Nat.lt_add_of_pos_right pos) (by omega) m next

/-- Two markers in the first p starts give the shorter bound p+2.
No periodicity is required. -/
theorem two_markers {a : Nat → Bool} {s n p : Nat}
    (short : ∀ t ≥ s, a t = true → a (t+1) = true → a (t+2) = false)
    (mark : ∃ i j, s ≤ i ∧ i < j ∧ j < s+p ∧ Marker a i ∧ Marker a j)
    (wrong : cell s 0 ≠ a s)
    (pass : ∀ t, s ≤ t → t < s+n → Pass a t) :
    n ≤ p+2 := by
  obtain ⟨i,j,lo,lt,hi,m,r⟩ := mark
  apply Nat.le_of_not_gt
  intro h
  exact marker_unique wrong pass short lo lt (by omega) m r

end Ruliology.CellularAutomata.Rule30FalseLimit

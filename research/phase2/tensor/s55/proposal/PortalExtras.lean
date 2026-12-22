/-! ## A 31-sample switch on an externally driven eastern row

The phases and recognition proof are from Rule30Quiet, PR 788.
The bit update is rightStep from Rule30GateTrapBranching, by
Tigran Nersissian with ChatGPT and Claude, kit 9673e6d. -/

def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

def phase (p i : Nat) : Bool := if p = 28 then false else motif (p+i)

theorem period (p t : Nat) : phase p (t+28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

theorem white (t : Nat) : phase 28 t = false := by simp [phase]

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- The first fourteen bits suffice to recover both the type and phase. -/
theorem identify {p q : Nat} (hp : p ≤ 28) (hq : q ≤ 28) (a : Nat)
    (h : ∀ i, i < 14 → phase p (a+i) = phase q (a+i)) : p = q := by
  let slide := fun z => if z = 28 then 28 else (z+a)%28
  have bound (z) : slide z ≤ 28 := by unfold slide; split <;> omega
  have eval (z i) : phase (slide z) i = phase z (a+i) := by
    by_cases e : z=28
    · simp [slide,e,white]
    · simp only [slide, ite_eq_right e, phase,
        ite_eq_right (show (z+a)%28 ≠ 28 by omega), motif, Nat.mod_add_mod, Nat.add_assoc]
  have same : slide p = slide q := by
    have eq := phase14 ⟨slide p, by have := bound p; omega⟩
      ⟨slide q, by have := bound q; omega⟩ (by
        intro i
        change phase (slide p) i.val = phase (slide q) i.val
        rw [eval,eval]
        exact h i i.isLt)
    exact congrArg Fin.val eq
  unfold slide at same
  split at same <;> split at same <;> omega

def Family (f : Nat → Bool) := ∃ p, p ≤ 28 ∧ f = phase p

theorem recognition : Identifies Family 14 := by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ a eq
  exact congrArg phase (identify hp hq a (fun i h => eq _ (by omega) (by omega)))

def rightStep (c : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| c.toNat) ^^^ (x ||| (x >>> 1)))

def blocks (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => rightStep true (rightStep true (rightStep true (rightStep false (blocks x k))))

def east (t : Nat) :=
  (blocks 3831238852164722145895867567868019119164153429088206808 t).testBit 0

set_option maxHeartbeats 2000000 in
private theorem read31 : (∀ i : Fin 31, east i = phase 27 i) ∧
    (∀ i : Fin 31, east (18+i.val) = phase 15 (18+i.val)) := by
  decide +kernel

/-- Seventeen consecutive rejected starts. The 31-sample windows at
0 and 18 both match, with a shared block of thirteen readings. -/
theorem driven31 : Switch Family east 28 14 31 0 := by
  have cyc : Cyclic Family 28 := by
    rintro _ ⟨p,_,rfl⟩
    exact period p
  apply switch_of_hits cyc recognition (by decide) (by decide) (by decide)
    (f:=phase 27) (g:=phase 15) ⟨27,by decide,rfl⟩ ⟨15,by decide,rfl⟩
  · intro eq
    have := identify (p:=27) (q:=15) (by decide) (by decide) 0
      (fun i _ => congrFun eq (0+i))
    omega
  · exact fun i _ hi => read31.1 ⟨i,hi⟩
  · intro i lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 18 ≤ i by omega)
    exact read31.2 ⟨j,by omega⟩

module

public import Growth

/-! Two exact witnesses with the very same additions, starting 010010... . -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair

open Rule30Jen Rule30Hearing Rule30GrowingRing

def size (w : Bool) := if w then 8 else 17

def words (w : Bool) : Nat → Nat × Nat
  | 0 => (if w then 2^36-1 else 0, if w then 58508992780 else 32592866161)
  | j+1 =>
    let (a,b) := words w j
    (b, (b/2+b%2*2^35) ^^^ (a ||| b))

def example36 (w : Bool) : History :=
  fun t j => (words w (if j < 24 then j else 24+(j-24)%36)).2.testBit (t%36)

private theorem agree (w : Bool) {t t' j j' : Nat} (u : t%36 = t'%36)
    (d : j=j' ∨ 24 ≤ j ∧ 24 ≤ j' ∧ (j-24)%36=(j'-24)%36) :
    example36 w t j = example36 w t' j' := by
  rcases d with rfl|⟨a,b,c⟩
  · rw [example36,example36,u]
  rw [example36,example36,u,ite_eq_right (by omega),ite_eq_right (by omega),c]

set_option maxHeartbeats 6000000 in
theorem sharp (w : Bool) :
    Driven (size w) (example36 w) (fun _ => w) ∧
    (∀ t, added (size w) (example36 w) t = decide (t%3 = 1)) ∧
    (∀ j t, example36 w (t+36) j = example36 w t j) ∧
    (∀ T p : Nat, 0 < p → (∀ t, T ≤ t → tip (example36 w) (t+p) = tip (example36 w) t) → 36 ≤ p) := by
  have st : ∀ w, ∀ j, j < 61 → ∀ t, t < 36 → example36 w (t+1) j =
      rule (example36 w t (j+1)) (example36 w t j) (if j=0 then w else example36 w t (j-1)) := by
    decide +kernel
  have en : ∀ w, ∀ t, t < 72 → example36 w t (size w+t) = true ∧
      example36 w (t+1) (size w+t) = decide (t%3 = 1) := by decide +kernel
  have endcell (t : Nat) : example36 w t (size w+t) = true ∧
      example36 w (t+1) (size w+t) = decide (t%3 = 1) := by
    by_cases lt : t < 72
    · exact en w t lt
    let q := 36+t%36
    have a := en w q (by unfold q; omega)
    rw [agree w (t' := t) (j' := size w+t) (by unfold q; omega) (by unfold q; omega),
        agree w (t := q+1) (t' := t+1) (j' := size w+t) (by unfold q; omega) (by unfold q; omega),
        show q%3=t%3 by unfold q; omega] at a
    exact a
  have gen : Driven (size w) (example36 w) (fun _ => w) := by
    refine ⟨by cases w <;> decide, fun t => (endcell t).1, ?_⟩
    intro t j _
    obtain ⟨r,hr,zero,eq⟩ : ∃ r, r < 61 ∧ (r=0 ↔ j=0) ∧
        (r=j ∨ 25 ≤ r ∧ 25 ≤ j ∧ (j-25)%36=(r-25)%36) := by
      by_cases a : j < 61
      · exact ⟨j,a,Iff.rfl,.inl rfl⟩
      exact ⟨25+(j-25)%36,by omega,by omega,by omega⟩
    have k := st w r hr (t%36) (by omega)
    rw [agree w (t' := t+1) (j' := j) (by omega) (by omega),
        agree w (t := t%36) (j := r+1) (t' := t) (j' := j+1) (by omega) (by omega),
        agree w (t := t%36) (j := r) (t' := t) (j' := j) (by omega) (by omega)] at k
    rw [k]
    by_cases c : j=0
    · rw [ite_eq_left c,ite_eq_left (zero.mpr c)]
    rw [ite_eq_right c,ite_eq_right (fun h => c (zero.mp h)),
      agree w (t := t%36) (j := r-1) (t' := t) (j' := j-1) (by omega) (by omega)]
  exact ⟨gen,fun t => (endcell t).2,fun _ _ => agree w (by omega) (.inl rfl),
    fun _ _ hp e => tip_min gen (W := 0) (w := w) (fun _ _ => rfl) hp e⟩

/-- In these two examples every adjacent pair, however far west,
    actually has least eventual common period 36. -/
theorem sharp_at_every_depth (w : Bool) (j : Nat) :
    (∀ t, example36 w (t+36) j = example36 w t j ∧
      example36 w (t+36) (j+1) = example36 w t (j+1)) ∧
    ∀ T p : Nat, 0 < p → (∀ t, T ≤ t → example36 w (t+p) j = example36 w t j ∧
      example36 w (t+p) (j+1) = example36 w t (j+1)) → 36 ≤ p := by
  obtain ⟨g,_,per,_⟩ := sharp w
  exact ⟨fun t => ⟨per j t,per _ t⟩,fun T p l e =>
    depth_pair_min g (W := 0) (w := w) (fun _ _ => rfl) j l (T := T) (S := T)
      (fun i h => (e i h).1) (fun i h => (e i h).2)⟩

end Ruliology.CellularAutomata.Rule30ShortPair

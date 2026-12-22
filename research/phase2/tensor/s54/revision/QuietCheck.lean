import Ruliology.CellularAutomata.Rule30Quiet

namespace QuietCheck
open Ruliology.CellularAutomata
open Rule30Diagonals Rule30Jen Rule30FourLeftSides Rule30FourFrontsBase
open Rule30FourFronts Rule30SeedLeftSide Rule30EdgeLocation

def Slip (b : Nat → Bool) (t : Nat) : Prop := b t ≠ b (t+28)

def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

def phase (p i : Nat) : Bool := if p = 28 then false else motif (p+i)

theorem period (p t : Nat) : phase p (t+28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

theorem white (t : Nat) : phase 28 t = false := by simp [phase]

/-! ## Recognising a phase and detecting a change -/

/-- An ordinary 28-sample window follows a template, on the absolute calendar. -/
def Good (b : Nat → Bool) (s : Nat) : Prop :=
  ∃ p, p ≤ 28 ∧ ∀ i, s ≤ i → i < s+28 → b i = phase p i

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- Thirteen consecutive samples can still be ambiguous. -/
theorem ambiguous : (5 : Nat) ≠ 17 ∧
    ∀ i : Fin 13, phase 5 i = phase 17 i := by decide +kernel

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

/-- A run of fourteen failed starts is the shortest possible break around
a slip. The two successful windows flanking it fix forty-three samples. -/
def Splice (b : Nat → Bool) (j : Nat) : Prop :=
  ∃ p q, ((p=18 ∧ q=17) ∨ (p=2 ∧ q=5)) ∧
    (∀ i, i<28 → b (j+i) = phase p i ∧ b (j+15+i) = phase q i) ∧
    ∀ i, i<15 → (Slip b (j+i) ↔ i=0 ∨ i=1 ∨ i=4 ∨ i=10 ∨ i=13 ∨ i=14)

private theorem local_phase {b : Nat → Bool} {j : Nat} (ok : Good b j) :
    ∃ p, p ≤ 28 ∧ ∀ i, i < 28 → b (j+i) = phase p i := by
  obtain ⟨p,hp,m⟩ := ok
  by_cases w : p = 28
  · exact ⟨28, by omega, fun i hi => by rw [m _ (by omega) (by omega), w, white, white]⟩
  · refine ⟨(p+j)%28,by omega, fun i hi => ?_⟩
    rw [m _ (by omega) (by omega)]
    simp only [phase,ite_eq_right w,ite_eq_right (show (p+j)%28 ≠ 28 by omega),
      motif, Nat.mod_add_mod, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
private theorem joint : ∀ p q : Fin 29,
    (∀ i : Fin 13, phase p (15+i.val) = phase q i.val) →
    (∃ i : Fin 15, phase p i.val ≠ phase q (13+i.val)) →
    ((p.val=18 ∧ q.val=17) ∨ (p.val=2 ∧ q.val=5)) ∧
    ∀ i : Fin 15, (phase p i.val ≠ phase q (13+i.val) ↔
      i.val=0 ∨ i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14) := by
  decide +kernel

theorem splice {b : Nat → Bool} {j k : Nat}
    (left : Good b j) (right : Good b (j+15))
    (lo : j ≤ k) (hi : k < j+15) (bad : Slip b k) :
    Splice b j := by
  obtain ⟨p,hp,P⟩ := local_phase left
  obtain ⟨q,hq,Q⟩ := local_phase right
  have eq (i : Nat) (h : i<15) : Slip b (j+i) ↔ phase p i ≠ phase q (13+i) := by
    unfold Slip
    rw [P _ (by omega), show j+i+28 = j+15+(13+i) by omega, Q _ (by omega)]
  obtain ⟨r,sl⟩ := joint ⟨p,by omega⟩ ⟨q,by omega⟩
    (fun i => by
      change phase p (15+i.val) = phase q i.val
      rw [← P _ (by omega), ← Q _ (by omega), Nat.add_assoc])
    ⟨⟨k-j,by omega⟩, (eq (k-j) (by omega)).mp (by rwa [show j+(k-j)=k by omega])⟩
  exact ⟨p,q,r,fun i h => ⟨P i h,Q i h⟩,fun i h => (eq i h).trans (sl ⟨i,h⟩)⟩


/-! The 29 calendars form a family with `P = 28` and `n = 14`. -/

def fam : (Nat → Bool) → Prop := fun f => ∃ p, p ≤ 28 ∧ f = phase p

theorem templates : Rule30Quiet.Templates fam 28 14 where
  le := by decide
  periodic := by
    rintro f ⟨p,hp,rfl⟩ t
    exact period p t
  determined := by
    rintro f g ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ a h
    rw [identify hp hq a h]

theorem good_iff (b : Nat → Bool) (s : Nat) : Good b s ↔ Rule30Quiet.Matches fam 28 b s := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨phase p, ⟨p,hp,rfl⟩, h⟩
  · rintro ⟨f,⟨p,hp,rfl⟩,h⟩
    exact ⟨p,hp,h⟩

/-- Two different members of period 28 that agree on thirteen samples differ on the fifteen
before them. -/
theorem split {f g : Nat → Bool} (pf : ∀ t, f (t+28) = f t) (pg : ∀ t, g (t+28) = g t)
    (ne : f ≠ g) (j : Nat) (agree : ∀ i, j+15 ≤ i → i < j+28 → f i = g i) :
    ∃ i, j ≤ i ∧ i < j+15 ∧ f i ≠ g i := by
  apply Classical.byContradiction
  intro none
  have near : ∀ i, j ≤ i → i < j+28 → f i = g i := by
    intro i u v
    by_cases e : i < j+15
    · exact Classical.byContradiction fun d => none ⟨i,u,e,d⟩
    · exact agree i (by omega) v
  have shift : ∀ c x, f (x+28*c) = f x ∧ g (x+28*c) = g x := by
    intro c x
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, ← Nat.add_assoc, pf, pg]; exact ih
  apply ne
  funext x
  have e : x+28*j = j+(x+28*j-j)%28+28*((x+28*j-j)/28) := by omega
  rw [← (shift j x).1, ← (shift j x).2, e, (shift _ _).1, (shift _ _).2]
  exact near _ (by omega) (by omega)

/-! The posted statements, recovered from the general ones. -/

theorem off14 {b : Nat → Bool} {k : Nat} (hk : 13 ≤ k) (bad : Slip b k) :
    ∃ s, k ≤ s+13 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+14 → ¬ Good b i := by
  obtain ⟨s,u,v,w⟩ := Rule30Quiet.failed_starts templates (by omega : 28 ≤ k+14+1) bad
  exact ⟨s,by omega,v,fun i x y => by rw [good_iff]; exact w i x (by omega)⟩

theorem off15_or_splice {b : Nat → Bool} {k : Nat} (hk : 14 ≤ k) (bad : Slip b k) :
    (∃ s, k ≤ s+14 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+15 → ¬ Good b i) ∨
    ∃ j, j ≤ k ∧ k < j+15 ∧ Splice b j ∧ ∀ i, j < i → i < j+15 → ¬ Good b i := by
  rcases Rule30Quiet.failed_starts_or_pair templates (by decide) (by omega : 28 ≤ k+14) bad with
    ⟨s,u,v,w⟩ | ⟨j,f,g,u,v,hf,hg,_,fl,gr,_,w⟩
  · exact .inl ⟨s,by omega,v,fun i x y => by rw [good_iff]; exact w i x (by omega)⟩
  · have l : Good b j := (good_iff _ _).2 ⟨f,hf,fl⟩
    have r : Good b (j+15) := (good_iff _ _).2 ⟨g,hg,gr⟩
    exact .inr ⟨j,u,by omega,splice l r u (by omega) bad,
      fun i x y => by rw [good_iff]; exact w i x (by omega)⟩

theorem finite_off {T a : Nat} (ha : T ≤ a) (old : 176804 ≤ a)
    (run : ∀ t, a ≤ t → t+87456 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+13)+87564 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+14 → ¬ Good (Rule30Quiet.samples 4 T) i := by
  obtain ⟨s,u,v,w⟩ := Rule30Quiet.finite_off templates (by decide) ha (by omega)
    (fun t x y => run t x (by omega))
  exact ⟨s,u,by omega,fun i x y => by rw [good_iff]; exact w i x (by omega)⟩

theorem finite_alternative {T a : Nat} (ha : T ≤ a) (old : 176800 ≤ a)
    (run : ∀ t, a ≤ t → t+87444 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    (∃ s, a ≤ T+4*s ∧ T+4*(s+14)+87552 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+15 → ¬ Good (Rule30Quiet.samples 4 T) i) ∨
    ∃ j, a ≤ T+4*j ∧ T+4*(j+15)+87552 ≤ 2*a ∧ Splice (Rule30Quiet.samples 4 T) j ∧
      ∀ i, j < i → i < j+15 → ¬ Good (Rule30Quiet.samples 4 T) i := by
  rcases Rule30Quiet.finite_alternative templates (by decide) ha (by omega)
      (fun t x y => run t x (by omega)) with
    ⟨s,u,v,w⟩ | ⟨j,f,g,u,v,hf,hg,ne,fl,gr,agree,w⟩
  · exact .inl ⟨s,u,by omega,fun i x y => by rw [good_iff]; exact w i x (by omega)⟩
  · have l : Good (Rule30Quiet.samples 4 T) j := (good_iff _ _).2 ⟨f,hf,fl⟩
    have r : Good (Rule30Quiet.samples 4 T) (j+15) := (good_iff _ _).2 ⟨g,hg,gr⟩
    obtain ⟨k,lo,hi,d⟩ := split (templates.periodic f hf) (templates.periodic g hg) ne j
      (fun i x y => agree i (by omega) y)
    have bad : Slip (Rule30Quiet.samples 4 T) k := by
      unfold Slip
      rw [fl k lo (by omega), gr (k+28) (by omega) (by omega), templates.periodic g hg]
      exact d
    exact .inr ⟨j,u,by omega,splice l r lo hi bad,
      fun i x y => by rw [good_iff]; exact w i x (by omega)⟩

#print axioms off14
#print axioms off15_or_splice
#print axioms finite_off
#print axioms finite_alternative

end QuietCheck

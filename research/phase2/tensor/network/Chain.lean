module
public import Universal

/-!
# A persistent chain to the complement is the exact obstruction

A compulsory pair forces equality on the two corresponding records.
It forces the same equality on their complements. The equivalence
closure of these edges either identifies a record with its complement,
or admits a globally self-dual two-colouring.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
open Rule30Jen

variable {D : Nat}

def flip (r : Record D) : Record D := fun i => !r i

@[simp] theorem flip_flip (r : Record D) : flip (flip r) = r := by
  funext i
  simp [flip]

inductive Joined (E : Record D → Record D → Prop) : Record D → Record D → Prop where
  | refl (x) : Joined E x x
  | step {x y} : E x y → Joined E x y
  | other {x y} : E x y → Joined E (flip x) (flip y)
  | symm {x y} : Joined E x y → Joined E y x
  | trans {x y z} : Joined E x y → Joined E y z → Joined E x z

variable {E : Record D → Record D → Prop} {x y : Record D}

theorem Joined.turn (a : Joined E x y) : Joined E (flip x) (flip y) := by
  induction a with
  | refl => exact .refl _
  | step e => exact .other e
  | other e => simp only [flip_flip]; exact .step e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- A connected pair together with the corresponding complementary pair. -/
private def unionOf (E : Record D → Record D → Prop) (x z : Record D) :=
  Joined E x z ∨ Joined E (flip x) z

private theorem representative (E : Record D → Record D → Prop) (x : Record D) :
    ∃ z, unionOf E x z := ⟨x,Or.inl (.refl _)⟩

private noncomputable def pick (E : Record D → Record D → Prop) (x : Record D) :=
  Classical.choose (representative E x)

private theorem samePick (eq : unionOf E x = unionOf E y) : pick E x = pick E y := by
  have c (p q : Record D → Prop) (hp : ∃ z, p z) (hq : ∃ z, q z) (e : p = q) :
      Classical.choose hp = Classical.choose hq := by
    subst q
    rfl
  exact c _ _ _ _ eq

private theorem Joined.pick_eq (h : Joined E x y) : pick E x = pick E y := by
  apply samePick
  funext z
  apply propext
  exact ⟨Or.imp (fun g => h.symm.trans g) (fun g => h.turn.symm.trans g),
    Or.imp (fun g => h.trans g) (fun g => h.turn.trans g)⟩

/-- A consistent graph has a globally self-dual extension, including on unused records. -/
theorem color (h : ∀ r, ¬Joined E r (flip r)) :
    ∃ F : AlignedReadout D, SelfDual F ∧ Respects E F := by
  classical
  let F := fun r => decide (Joined E r (pick E r))
  refine ⟨F,?_,?_⟩
  · intro r
    change F (flip r) = !(F r)
    have s : pick E (flip r) = pick E r := by
      apply samePick
      funext z
      simp only [unionOf,flip_flip]
      exact propext or_comm
    unfold F
    apply Bool.eq_iff_iff.mpr
    simp only [s,decide_eq_true_eq]
    rw [show ∀ a : Bool, ((!a) = true) = (a = false) from by intro a;cases a <;> simp,
      decide_eq_false_iff_not]
    constructor
    · exact fun a b => h _ (b.trans a.symm)
    · exact fun a => (show unionOf E r (pick E r) from
        Classical.choose_spec (representative E r)).resolve_left a
  · intro r s e
    have g := Joined.step e
    apply Bool.eq_iff_iff.mpr
    simp only [F,decide_eq_true_eq,g.pick_eq]
    exact ⟨fun a => g.symm.trans a, fun a => g.trans a⟩

theorem Joined.constant {F : AlignedReadout D} (a : Respects E F)
    (b : ∀ r s, E r s → F (flip r) = !(F r) ∧ F (flip s) = !(F s))
    (path : Joined E x y) : F x = F y := by
  induction path with
  | refl => rfl
  | step e => exact a _ _ e
  | other e => rw [(b _ _ e).1,(b _ _ e).2,a _ _ e]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- Vertices on a nontrivial path have a real compulsory date on one side. -/
private theorem support (Q : Record D → Prop)
    (b : ∀ r s, E r s → Q r ∧ Q s) (f : ∀ r, Q r → Q (flip r))
    (path : Joined E x y) : x = y ∨ Q x ∧ Q y := by
  induction path with
  | refl => exact Or.inl rfl
  | step e => exact Or.inr (b _ _ e)
  | other e => exact Or.inr ⟨f _ (b _ _ e).1,f _ (b _ _ e).2⟩
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ ih jh =>
    rcases ih with rfl | ⟨l,_⟩
    · exact jh
    rcases jh with rfl | ⟨_,r⟩
    · exact Or.inr ⟨l,by assumption⟩
    exact Or.inr ⟨l,r⟩

/-- The graph works for any selected subset of compulsory dates. -/
theorem obstruction (hd : 1 ≤ D) {m : Nat → Nat} {S : Nat → Prop}
    (safe : ∀ v, S v → Required D m v) :
    (∃ F : AlignedReadout D, Full.Lossless F ∧
      ∃ p N : Nat, 0 < p ∧ Fills S F p N) ↔
    ∀ r : Record D, ¬Joined (Persistent S) r (flip r) := by
  constructor
  · rintro ⟨F,ok,e⟩ r path
    have a := (eventually_iff S F).mp e
    let Q := fun z => F (flip z) = !(F z)
    have q : ∀ t, S t → Q (aligned D t) := by
      intro t ht
      obtain ⟨d,b,w,j⟩ := safe _ ht
      exact Full.dualAtOpen hd ok d b w ((firstEastError_iff orbit_cell b w).mp j)
    have b : ∀ u v : Record D, Persistent S u v → Q u ∧ Q v := by
      intro u v h
      obtain ⟨t,w,_,_,g,k,_,rfl,rfl⟩ := h 1 0 (by decide)
      exact ⟨q _ g,q _ k⟩
    have f : ∀ u, Q u → Q (flip u) := by
      intro u h
      change F (flip u) = !(F u) at h
      simp only [Q,flip_flip,h,Bool.not_not]
    have no : ∀ z : Bool, z ≠ !z := by decide
    rcases support Q b f path with eq | ⟨fr,_⟩
    · exact no _ (congrFun eq 0)
    exact no _ ((path.constant a b).trans fr)
  · intro h
    obtain ⟨F,dual,a⟩ := color h
    exact ⟨F,fullOfDual hd dual,(eventually_iff S F).mpr a⟩

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Network

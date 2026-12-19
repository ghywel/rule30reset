module
public import Chain

/-!
# What changes if the observer itself can follow a clock?

The absence of a persistent opposite pair suffices to make the report
constant by choosing a different lossless readout on each phase. Longer
chains are relevant precisely because a single observer must be reused.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
open Rule30Jen

variable {D : Nat}

/-- The observer can be chosen separately for each phase. -/
def Scheduled (D : Nat) (S : Nat → Prop) : Prop :=
  ∃ p N : Nat, 0 < p ∧ ∃ F : Nat → AlignedReadout D, (∀ a, Full.Lossless (F a)) ∧
    ∃ b : Nat → Bool, ∀ t ≥ N, S t → F (t%p) (aligned D t) = b (t%p)

theorem scheduled_iff {S : Nat → Prop} {m : Nat → Nat} (hd : 1 ≤ D)
    (safe : ∀ t, S t → Required D m t) :
    Scheduled D S ↔ ∀ r : Record D, ¬Persistent S r (flip r) := by
  constructor
  · rintro ⟨p,N,pos,F,ok,b,f⟩ r e
    obtain ⟨v,w,a,h,i,j,k,u,z⟩ := e p N pos
    obtain ⟨d,l,g,c⟩ := safe v i
    have op := Full.dualAtOpen hd (ok (v%p)) d l g
      ((firstEastError_iff orbit_cell l g).mp c)
    have rev : aligned D w = fun x => !aligned D v x := by rw [u,z];rfl
    have eq := f w h j
    rw [← k,rev,op,f _ a i] at eq
    exact (by decide : ∀ a : Bool, (!a) ≠ a) _ eq
  · intro no
    obtain ⟨p,N,pos,stable⟩ := stabilize D S
    have one (a : Nat) : ∃ F : AlignedReadout D, Full.Lossless F ∧
        ∀ t, N ≤ t ∧ S t ∧ t%p=a → F (aligned D t) = false := by
      let A := fun t => N ≤ t ∧ S t ∧ t%p=a
      apply (Full.fits_iff_parity hd A m (fun v h => safe _ h.2.1) (fun _ => false)).mpr
      rintro v w ⟨l,i,x⟩ ⟨h,j,y⟩ same
      rcases (orient_eq _ _).mp same with eq|eq
      · rw [eq]
      · exact (no _ ((stable p N pos (Nat.dvd_refl _) (Nat.le_refl _) _ _).mp
          ⟨v,w,l,h,i,j,x.trans y.symm,rfl,eq⟩)).elim
    exact ⟨p,N,pos,fun a => Classical.choose (one a),
      fun a => (Classical.choose_spec (one a)).1, fun _ => false,
      fun t h g => (Classical.choose_spec (one (t%p))).2 t ⟨h,g,rfl⟩⟩

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Network

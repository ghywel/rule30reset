module
public import Chain
public import Pivotal

/-!
# The graph of remote physical switches

For each modulus, two records must share a phase on which each kind of
first exit can be toggled arbitrarily far to the east. This lives on
records alone. The dates, bit positions and prepared launches may vary.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
open Rule30Jen

variable {D : Nat}

/-- A colour of the first arrival, selected on the original seed. -/
def Target (p a : Nat) (r : Record D) (v : Nat) : Prop :=
  D-1 ≤ v ∧ cell v 0 = false ∧ v % p = a ∧ aligned D v = r

def Sensitive (p a : Nat) (r : Record D) : Prop :=
  ∀ n : Nat, ∃ j ≥ n, ∃ z, ¬Arrival.Exit (Target p a r) z ∧
    Arrival.Exit (Target p a r) (Arrival.flip z j)

/-- One edge of a graph independent of any proposed period or observer. -/
def Link (r s : Record D) : Prop :=
  ∀ p : Nat, 0 < p → ∃ a < p, Sensitive p a r ∧ Sensitive p a s

private theorem frequentClass {p : Nat} (H : Nat → Nat → Prop)
    (many : ∀ N, ∃ a < p, ∃ n ≥ N, H a n) : ∃ a < p, ∀ N, ∃ n ≥ N, H a n := by
  apply Classical.byContradiction
  intro none
  have finite (k) (le : k ≤ p) : ∃ b, ∀ a < k, ∀ n ≥ b, ¬H a n := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨b,low⟩ := ih (by omega)
      have last : ∃ c, ∀ n ≥ c, ¬H k n := by
        apply Classical.byContradiction
        intro no
        refine none ⟨k,by omega,fun c => Classical.byContradiction fun z => ?_⟩
        exact no ⟨c,fun n l e => z ⟨n,l,e⟩⟩
      obtain ⟨c,last⟩ := last
      refine ⟨b+c,fun a h n g => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with u|rfl
      · exact low _ u _ (by omega)
      · exact last _ (by omega)
  obtain ⟨b,e⟩ := finite p (Nat.le_refl _)
  obtain ⟨a,l,n,h,g⟩ := many b
  exact e a l n h g

theorem persistent_iff (r s : Record D) :
    Persistent (Required D id) r s ↔ Link r s := by
  constructor
  · intro edge p hp
    let H := fun a n => (∃ v ≥ n, Target p a r v ∧ FirstEastError v cell v) ∧
      (∃ w ≥ n, Target p a s w ∧ FirstEastError w cell w)
    have h (N) : ∃ a < p, ∃ n ≥ N, H a n := by
      obtain ⟨v,w,h,k,⟨d,_,c,l⟩,⟨e,_,b,j⟩,g,f,z⟩ := edge p N hp
      exact ⟨v%p,Nat.mod_lt _ hp,N,Nat.le_refl _,
        ⟨v,h,⟨d,c,rfl,f⟩,l⟩,⟨w,k,⟨e,b,g.symm,z⟩,j⟩⟩
    obtain ⟨a,ha,f⟩ := frequentClass H h
    have freq (N) : H a N := by
      obtain ⟨n,h,⟨v,b,g⟩,⟨w,c,k⟩⟩ := f N
      exact ⟨⟨v,by omega,g⟩,⟨w,by omega,k⟩⟩
    exact ⟨a,ha,(Arrival.late_iff_pivotal _).mp (fun N => (freq N).1),
      (Arrival.late_iff_pivotal _).mp (fun N => (freq N).2)⟩
  · intro h p N pos
    obtain ⟨a,_,l,k⟩ := h p pos
    obtain ⟨v,g,⟨d,c,e,f⟩,m⟩ := (Arrival.late_iff_pivotal _).mpr l N
    obtain ⟨w,b,⟨q,y,j,z⟩,n⟩ := (Arrival.late_iff_pivotal _).mpr k N
    exact ⟨v,w,g,b,⟨d,Nat.le_refl _,c,m⟩,⟨q,Nat.le_refl _,y,n⟩,e.trans j.symm,f,z⟩

/-- Exact criterion for existence of a periodic completion on some tail
of the actual seed, allowing all the past from birth. -/
theorem physical_test (hd : 1 ≤ D) :
    (∃ F : AlignedReadout D, Full.Lossless F ∧
      ∃ p N : Nat, 0 < p ∧ Fills (Required D id) F p N) ↔
    ∀ r : Record D, ¬Joined Link r (flip r) := by
  have e : @Persistent D (Required D id) = @Link D :=
    funext fun r => funext fun s => propext (persistent_iff r s)
  rw [← e]
  exact obstruction (m:=id) hd (fun _ g => g)

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Network

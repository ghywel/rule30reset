import CornerGates
import EastCorner
import DrivenCollision

/-! Count the corner events inside the actual (2L+2)-bit physical cube.
The bijection below also applies to any restriction insensitive to the
pivot bits, in particular to specified values on the two eastern sites. -/
namespace CornerGateFibre
open CornerGates (Word read fill Event)
open DrivenCollision (Seed background readSeed)
open FlipRecord (pairWord)

theorem physical_split (n : Nat) (x : TracePairs.Row) (event : Event (n+2) x) (a b c d : Bool) :
    pairWord (EastCorner.corner n x a b) (n+2) = pairWord (EastCorner.corner n x c d) (n+2) ↔
      (a||b)=(c||d) := by
  apply EastCorner.split
  · simpa using event.1
  · intro s lt
    have h := event.2 (s+1) (by omega) (by omega)
    rwa [show ((n+2:Nat):Int)-1-(s+1:Nat) = (n:Int)-s by omega] at h

def getPivots {L : Nat} (x : TracePairs.Row) : Word L := fun i => x (read L i).pivot

noncomputable def fillSeed {L : Nat} (seed : Seed L) (u : Word L) : Seed L :=
  readSeed L (fill (background seed) u)

theorem fillSeed_background {L : Nat} (seed : Seed L) (u : Word L) :
    background (fillSeed seed u) = fill (background seed) u := by
  apply DrivenCollision.read_background
  intro q far
  rw [CornerGates.fill_away _ _ q (by
    intro i hi; by_cases zero : i=0 <;> simp [CornerGates.read,TracePairs.cell,zero] <;> omega)]
  simp [background,PhysicalEntropy.row,show ¬(-(L:Int)-1≤q ∧ q≤L) by omega]

theorem get_fill {L : Nat} (x : TracePairs.Row) (u : Word L) :
    getPivots (fill x u) = u := by funext i; exact CornerGates.fill_at x u i

private theorem last_fill {L : Nat} (x : TracePairs.Row) (u v : Word L) :
    fill (fill x u) v = fill x v := by
  classical
  funext q
  by_cases p : ∃ i : Fin L, (read L i).pivot=q <;> simp [fill,p]

private theorem fill_own {L : Nat} (x : TracePairs.Row) : fill x (@getPivots L x)=x := by
  classical
  funext q
  by_cases p : ∃ i : Fin L, (read L i).pivot=q
  · obtain ⟨i,rfl⟩ := p
    exact CornerGates.fill_at x _ i
  · simp [fill,p]

private theorem fillSeed_twice {L : Nat} (s : Seed L) (u v : Word L) :
    fillSeed (fillSeed s u) v = fillSeed s v := by
  change readSeed L (fill (background (fillSeed s u)) v) = readSeed L (fill (background s) v)
  rw [fillSeed_background,last_fill]

private theorem fillSeed_own {L : Nat} (s : Seed L) :
    fillSeed s (getPivots (background s))=s := by
  simp only [fillSeed,fill_own,DrivenCollision.background_read]

noncomputable def winning {L : Nat} (hL : 2≤L) (s : Seed L) : Word L :=
  Classical.choose (CornerGates.unique_assignment L hL (background s))

private theorem winning_good {L : Nat} (hL : 2≤L) (s : Seed L) :
    Event L (background (fillSeed s (winning hL s))) := by
  rw [fillSeed_background]
  exact (Classical.choose_spec (CornerGates.unique_assignment L hL (background s))).1

private theorem win_fill {L : Nat} (hL : 2≤L) (s : Seed L) (u : Word L) :
    winning hL (fillSeed s u)=winning hL s := by
  apply (Classical.choose_spec (CornerGates.unique_assignment L hL (background s))).2
  have good := winning_good hL (fillSeed s u)
  rwa [fillSeed_twice,fillSeed_background] at good

private theorem win_good {L : Nat} (hL : 2≤L) (s : Seed L) (good : Event L (background s)) :
    winning hL s=getPivots (background s) := by
  symm
  apply (Classical.choose_spec (CornerGates.unique_assignment L hL (background s))).2
  rwa [fill_own]

def Stable {L : Nat} (P : Seed L → Prop) := ∀ s u, P (fillSeed s u) ↔ P s
abbrev Satisfies {L : Nat} (P : Seed L → Prop) := { s : Seed L // P s }
abbrev Good {L : Nat} (P : Seed L → Prop) := { s : Seed L // P s ∧ Event L (background s) }

noncomputable def pack {L : Nat} (hL : 2≤L) {P : Seed L → Prop} (hp : Stable P)
    (x : Satisfies P) : Good P × Word L :=
  ⟨⟨fillSeed x.val (winning hL x.val),(hp _ _).2 x.property,winning_good hL x.val⟩,
    getPivots (background x.val)⟩

noncomputable def unpack {L : Nat} {P : Seed L → Prop} (hp : Stable P)
    (x : Good P × Word L) : Satisfies P :=
  ⟨fillSeed x.1.val x.2,(hp _ _).2 x.1.property.1⟩

theorem unpack_pack {L : Nat} (hL : 2≤L) {P : Seed L → Prop} (hp : Stable P)
    (x : Satisfies P) : unpack hp (pack hL hp x)=x := by
  apply Subtype.ext
  simp only [unpack,pack,fillSeed_twice,fillSeed_own]

theorem pack_unpack {L : Nat} (hL : 2≤L) {P : Seed L → Prop} (hp : Stable P)
    (x : Good P × Word L) : pack hL hp (unpack hp x)=x := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [unpack,pack,fillSeed_twice,win_fill,win_good hL x.1.val x.1.property.2,fillSeed_own]
  · simp only [unpack,pack,fillSeed_background,get_fill]

def CornerValues (L : Nat) (a b : Bool) (s : Seed L) :=
  background s ((L:Int)-1)=a ∧ background s (L:Int)=b

theorem corner_stable (L : Nat) (a b : Bool) : Stable (CornerValues L a b) := by
  intro s u
  simp only [CornerValues,fillSeed_background,
    CornerGates.corner_fixed _ u ((L:Int)-1) (by omega),CornerGates.corner_fixed _ u (L:Int) (by omega)]

end CornerGateFibre

module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal

/-!
# Which records must a full-line observer separate?

An optional companion to the arbitrary-input theorem. The local test only
uses records of full evolutions in a common centre and west-prefix class.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Full
open Rule30Jen

def Orbit (x : Nat → Int → Bool) : Prop :=
  ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))

def Test {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x y, Orbit x → Orbit y →
    (∀ i < D+1, x i 0 = y i 0) →
    (∀ i < D-1, x i (-1) = y i (-1)) →
    x (D-1) 0 = false →
    F (historyAligned x D (D-1)) = F (historyAligned y D (D-1)) →
    x (D-1) (-1) = y (D-1) (-1)

def Lossless {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ (L : Nat) x y, Orbit x → Orbit y →
    (∀ i < L, x i 0 = y i 0) →
    (∀ i < D-1, i+1 < L → x i (-1) = y i (-1)) →
    (∀ i, D ≤ i+1 → i+1 < L → x i 0 = false →
      F (historyAligned x D i) = F (historyAligned y D i)) →
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int))

private theorem align (x : Nat → Int → Bool) (D s : Nat) :
    historyAligned (fun j => x (s+j)) D (D-1) = historyAligned x D (s+(D-1)) := by
  funext j
  simp only [historyAligned]
  rw [show s + (D-1-(j.val-1)) = s+(D-1)-(j.val-1) by omega]

theorem lossless_iff_test {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Lossless F ↔ Test F := by
  constructor
  · intro h x y hx hy c w white e
    exact h (D+1) x y hx hy c (fun i hi _ => w i hi)
      (fun i late hi _ => by rwa [show i=D-1 by omega]) (D-1) 1 (by omega)
  intro h L x y hx hy c w read
  have eq (i : Nat) (hi : i+1 < L) : x i (-1) = y i (-1) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < D-1
      · exact w i early hi
      cases white : x i 0 with
      | true =>
        have nxt := c (i+1) hi
        rw [hx i 0, hy i 0, ← c i (by omega), white] at nxt
        exact (by decide : ∀ a b r s : Bool, rule a true r = rule b true s → a=b) _ _ _ _ nxt
      | false =>
        let s := i-(D-1)
        have ends : s+(D-1)=i := by omega
        have shift (z) (hz : Orbit z) : Orbit (fun t => z (s+t)) :=
          fun t j => hz (s+t) j
        have last := h _ _ (shift x hx) (shift y hy)
          (fun j hj => c (s+j) (by omega))
          (fun j hj => ih (s+j) (by omega) (by omega))
          (by simpa only [ends] using white)
          (by rw [align,align,ends]; exact read i (by omega) hi white)
        simpa only [ends] using last
  have a : History L x := fun t _ j _ => hx t j
  have b : History L y := fun t _ j _ => hy t j
  exact decodeTriangle a b c (fun i hi _ =>
    ⟨1,by decide,by omega,(fun z => z ⟨1,by decide⟩),fun _ => rfl,eq i hi⟩)

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Full

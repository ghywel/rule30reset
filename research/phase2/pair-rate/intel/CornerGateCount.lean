import CornerGateFibre
import CubeFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-! Exact fair-cube mass of the gates exposing the two-bit corner. -/
namespace CornerGateCount
noncomputable section
open DrivenCollision (Seed background)
open CornerGateFibre (Good Satisfies Stable CornerValues)
open CornerGates (Event Word)

private theorem bool_card : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_bool]

def decompose {L : Nat} (hL : 2≤L) {P : Seed L → Prop} (hp : Stable P) :
    Satisfies P ≃ (Good P × Word L) :=
  ⟨CornerGateFibre.pack hL hp,CornerGateFibre.unpack hp,
   CornerGateFibre.unpack_pack hL hp,CornerGateFibre.pack_unpack hL hp⟩

/-- The restricted sample space has exactly 2^L times as many points as
the restricted corner event whenever the restriction ignores its pivots. -/
theorem cardinal_factor {L : Nat} (hL : 2≤L) {P : Seed L → Prop} (hp : Stable P) :
    Nat.card (Satisfies P) = Nat.card (Good P) * 2^L := by
  have h := Nat.card_congr (decompose hL hp)
  rw [Nat.card_prod] at h
  simpa only [Word,Nat.card_fun,bool_card,Nat.card_fin] using h

abbrev Small L := Fin (2*L) → Bool
abbrev SmallGood L := {b : Small L // Event L (PhysicalEntropy.row L (CubeFin.extend b))}

def pad (L : Nat) (b : Small L) : Seed L := fun i => CubeFin.extend b i.val
def trim (L : Nat) (s : Seed L) : Small L := fun i => s ⟨i.val,by omega⟩

theorem pad_background (L : Nat) (b : Small L) :
    background (pad L b) = PhysicalEntropy.row L (CubeFin.extend b) := by
  unfold background
  apply congrArg (PhysicalEntropy.row L)
  funext i
  by_cases h : i<2*L+2
  · simp [DrivenCollision.extend,h,pad]
  · simp [DrivenCollision.extend,h,CubeFin.extend,show ¬i<2*L by omega]

private theorem ends (L : Nat) (s : Seed L) : CornerValues L false false s ↔
    s ⟨2*L,by omega⟩=false ∧ s ⟨2*L+1,by omega⟩=false := by
  have coords (i : Fin (2*L+2)) : background s (PhysicalEntropy.coordinate L i.val) = s i :=
    congrFun (DrivenCollision.background_read s) i
  have a := coords ⟨2*L,by omega⟩
  have b := coords ⟨2*L+1,by omega⟩
  rw [show PhysicalEntropy.coordinate L (2*L)=(L:Int)-1 by dsimp [PhysicalEntropy.coordinate]; omega] at a
  rw [show PhysicalEntropy.coordinate L (2*L+1)=(L:Int) by dsimp [PhysicalEntropy.coordinate]; omega] at b
  unfold CornerValues
  rw [a,b]

private theorem pad_ends (L : Nat) (b : Small L) : CornerValues L false false (pad L b) := by
  rw [ends]
  simp [pad,CubeFin.extend]

private theorem trim_pad (L : Nat) (b : Small L) : trim L (pad L b)=b := by
  funext i; simp [trim,pad,CubeFin.extend,i.isLt]

private theorem pad_trim (L : Nat) (s : Seed L) (fixed : CornerValues L false false s) :
    pad L (trim L s)=s := by
  have h := (ends L s).mp fixed
  funext i
  by_cases lt : i.val<2*L
  · simp [pad,CubeFin.extend,trim,lt]
  · by_cases eq : i.val=2*L
    · have ind : i=⟨2*L,by omega⟩ := Fin.ext eq
      simpa [pad,CubeFin.extend,ind] using h.1.symm
    · have ilt := i.isLt
      have last : i.val=2*L+1 := by omega
      have ind : i=⟨2*L+1,by omega⟩ := Fin.ext last
      simpa [pad,CubeFin.extend,ind] using h.2.symm

def smallEquiv (L : Nat) : Small L ≃ Satisfies (CornerValues L false false) where
  toFun b := ⟨pad L b,pad_ends L b⟩
  invFun s := trim L s.val
  left_inv := trim_pad L
  right_inv s := Subtype.ext (pad_trim L s.val s.property)

def goodEquiv (L : Nat) : SmallGood L ≃ Good (CornerValues L false false) where
  toFun b := ⟨pad L b.val,pad_ends L b.val,(pad_background L b.val).symm ▸ b.property⟩
  invFun s := ⟨trim L s.val,by
    rw [←pad_background,pad_trim _ _ s.property.1]
    exact s.property.2⟩
  left_inv b := Subtype.ext (trim_pad L b.val)
  right_inv s := Subtype.ext (pad_trim L s.val s.property.1)

/-- Exactly 2^L of the 2^(2L) held-background settings expose the corner
at the final two coordinates. Those final two bits are both set to white
in the representative of each four-point face. -/
theorem gate_count (L : Nat) (hL : 2≤L) :
    Nat.card {b : Fin (2*L) → Bool // Event L (PhysicalEntropy.row L (CubeFin.extend b))} = 2^L := by
  have h := cardinal_factor hL (CornerGateFibre.corner_stable L false false)
  rw [←Nat.card_congr (smallEquiv L),←Nat.card_congr (goodEquiv L)] at h
  have size : Nat.card (Small L) = 2^(2*L) := by
    simp only [Small,Nat.card_fun,bool_card,Nat.card_fin]
  rw [size,show 2*L=L+L by omega,pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos L) h.symm

end
end CornerGateCount

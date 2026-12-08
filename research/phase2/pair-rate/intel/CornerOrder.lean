import CubeRotation
import CubeCollision

/-! Moving the two highest physical seed coordinates into the innermost
branches preserves both the observed-word multiplicities and the total
number of directed pivotal edges. -/
namespace CornerOrder
open CubeBoundary (Row rot sumx total flipBit write tab)

private theorem residue (m i : Nat) (hi : i<m+2) :
    (i+2)%(m+2) = if i<m then i+2 else i-m := by
  by_cases h : i<m
  · simp [h,Nat.mod_eq_of_lt (by omega : i+2<m+2)]
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega)]
    rw [Nat.mod_eq_of_lt (by omega : i+2-(m+2)<m+2)]
    omega

private theorem residue_inj (m i q : Nat) (hi : i<m+2) (hq : q<m+2) :
    (i+2)%(m+2)=(q+2)%(m+2) ↔ i=q := by
  rw [residue m i hi,residue m q hq]
  split <;> split <;> omega

theorem rotate_switch (m i : Nat) (u : Row) (hi : i<m+2) :
    rot (m+2) 2 (flipBit u ((i+2)%(m+2))) = flipBit (rot (m+2) 2 u) i := by
  funext q
  by_cases low : q<m+2
  · by_cases eq : q=i
    · subst q; simp [rot,flipBit,write,hi]
    · have diff := mt (residue_inj m q i low hi).1 eq
      simp [rot,flipBit,write,low,eq,diff]
  · have neq : q≠i := by omega
    have small := Nat.mod_lt (i+2) (by omega : 0<m+2)
    have miss : q≠(i+2)%(m+2) := by omega
    simp [rot,flipBit,write,low,neq,miss]

private theorem total_congr (k : Nat) (f g : Nat → Nat) (h : ∀ i<k, f i=g i) :
    total k f=total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih (fun i hi => h i (by omega)),h k (by omega)]

private theorem first_two (m : Nat) (f : Nat → Nat) :
    total (m+2) f = f 0+f 1+total m (fun i => f (i+2)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (m+2) f+f (m+2) = f 0+f 1+(total m (fun i => f (i+2))+f (m+2))
    rw [ih,Nat.add_assoc]

/-- The cyclic move on the coordinate index, independently of its move on
the fair input cube. -/
theorem rotate_total (m : Nat) (f : Nat → Nat) :
    total (m+2) (fun i => f ((i+2)%(m+2)))=total (m+2) f := by
  let g := fun i => f ((i+2)%(m+2))
  have a := total_congr m g (fun i => f (i+2)) (fun i hi => by
    dsimp [g]; rw [Nat.mod_eq_of_lt (by omega)])
  have b : g m=f 0 := by simp [g]
  have c : g (m+1)=f 1 := by
    dsimp [g]; rw [residue m (m+1) (by omega),ite_eq_right (by omega)]; simp
  change total m g + g m +g (m+1) = total (m+2) f
  rw [a,b,c,first_two]; omega

theorem changes_order (m : Nat) (x : Row) (f : Row → Nat) :
    (tab (m+2) x (fun u => f (rot (m+2) 2 u))).changes = (tab (m+2) x f).changes := by
  rw [CubeBoundary.changes_tab,CubeBoundary.changes_tab]
  let charge := fun u i => (decide (f (flipBit u i)≠f u)).toNat
  have point (u : Row) :
      total (m+2) (fun j => (decide (f (rot (m+2) 2 (flipBit u j))≠f (rot (m+2) 2 u))).toNat) =
        total (m+2) (charge (rot (m+2) 2 u)) := by
    rw [←rotate_total m (fun j => (decide (f (rot (m+2) 2 (flipBit u j))≠f (rot (m+2) 2 u))).toNat)]
    apply total_congr
    intro i hi
    rw [rotate_switch m i u hi]
  rw [CubeBoundary.sumx_congr _ _ point]
  exact CubeBoundary.sumx_rotate (m+2) 2 x (fun u => total (m+2) (charge u)) (by omega)

theorem mass_order (m : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    ((tab (m+2) x (fun u => f (rot (m+2) 2 u))).fibre i).mass = ((tab (m+2) x f).fibre i).mass := by
  rw [CubeCollision.mass_indicator,CubeCollision.mass_indicator]
  exact CubeBoundary.sumx_rotate (m+2) 2 x (fun u => (decide (f u=i)).toNat) (by omega)

end CornerOrder

import CubeTable

/-! Counting an observable with its physical fibres. In particular the
sum of squared fibre sizes counts all ordered pairs with the same label. -/
namespace CubeCollision
open CubeBoundary (Row sumx total tab Table Fibre)

private theorem total_plus (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem point (k j : Nat) (g : Nat → Nat) :
    total k (fun i => (decide (j=i)).toNat * g i) = if j<k then g j else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih]
    by_cases eq : j=k
    · subst k; simp
    · by_cases h : j<k <;> simp [eq,h,show (j<k+1) ↔ j<k by omega]

/-- Sum an arbitrary nonnegative payoff by fibre multiplicity. -/
theorem sumx_payoff (n k : Nat) (x : Row) (f : Row → Nat) (g : Nat → Nat)
    (covered : ∀ u, f u<k) :
    sumx n x (fun u => g (f u)) = total k (fun i => ((tab n x f).fibre i).mass * g i) := by
  induction n generalizing x with
  | zero => simp only [sumx,tab,Table.fibre,Fibre.mass,point,ite_eq_left (covered x)]
  | succ n ih => simp only [sumx,tab,Table.fibre,Fibre.mass,Nat.add_mul,total_plus,ih]

/-- The size of the actual physical input fibre, with no support restriction. -/
theorem mass_indicator (n : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    ((tab n x f).fibre i).mass = sumx n x (fun u => (decide (f u=i)).toNat) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [tab,Table.fibre,Fibre.mass,sumx,ih]

/-- Exactly the ordered pair count; no independence assumptions concerning
different output labels enter this identity. -/
theorem squared_mass_collision (n k : Nat) (x : Row) (f : Row → Nat) (covered : ∀ u, f u<k) :
    total k (fun i => ((tab n x f).fibre i).mass * ((tab n x f).fibre i).mass) =
      sumx n x (fun u => sumx n x (fun v => (decide (f u=f v)).toNat)) := by
  rw [←sumx_payoff n k x f (fun i => ((tab n x f).fibre i).mass) covered]
  apply CubeBoundary.sumx_congr
  intro u
  rw [mass_indicator]
  apply CubeBoundary.sumx_congr
  intro v
  by_cases eq : f u=f v <;> simp [eq,Ne.symm]

end CubeCollision

import CubeBoundary

/-! Tabulate a physical observable on finitely many free Boolean coordinates.
The directed label-changing edge count is exactly the sum of actual single-bit
pivotality indicators, including both orientations of each changed edge. -/
namespace CubeBoundary

abbrev Row := Nat → Bool

def write (x : Row) (i : Nat) (b : Bool) : Row := fun q => if q=i then b else x q

def flipBit (x : Row) (i : Nat) : Row := write x i (!(x i))

def tab : (n : Nat) → Row → (Row → Nat) → Table n
  | 0,x,f => .leaf (f x)
  | n+1,x,f => .fork (tab n (write x n false) f) (tab n (write x n true) f)

def sumx : Nat → Row → (Row → Nat) → Nat
  | 0,x,f => f x
  | n+1,x,f => sumx n (write x n false) f + sumx n (write x n true) f

theorem sumx_add (n : Nat) (x : Row) (f g : Row → Nat) :
    sumx n x (fun u => f u+g u) = sumx n x f + sumx n x g := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [sumx,ih]; omega

theorem sumx_const (n : Nat) (x : Row) (c : Nat) :
    sumx n x (fun _ => c) = 2^n*c := by
  induction n generalizing x with
  | zero => simp [sumx]
  | succ n ih => simp [sumx,ih,Nat.pow_succ,Nat.mul_right_comm]; omega

theorem sumx_congr (n : Nat) (x : Row) {f g : Row → Nat} (h : ∀ u, f u = g u) :
    sumx n x f = sumx n x g := by rw [show f=g from funext h]

theorem sumx_le (n : Nat) (x : Row) {f g : Row → Nat} (h : ∀ u, f u ≤ g u) :
    sumx n x f ≤ sumx n x g := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact Nat.add_le_add (ih _) (ih _)

theorem tab_covered (n : Nat) (x : Row) (f : Row → Nat) (k : Nat) (h : ∀ u, f u<k) :
    Table.covered k (tab n x f) := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact ⟨ih _,ih _⟩

private theorem write_flip_comm (x : Row) (k j : Nat) (b : Bool) (h : k≠j) :
    write (flipBit x j) k b = flipBit (write x k b) j := by
  funext q
  by_cases a : q=k
  · subst q; simp [write,flipBit,h]
  · by_cases d : q=j
    · subst q; simp [write,flipBit,Ne.symm h]
    · simp [write,flipBit,a,d]

theorem flip_write_same (x : Row) (j : Nat) (b : Bool) :
    flipBit (write x j b) j = write x j (!b) := by
  funext q
  by_cases h : q=j <;> simp [write,flipBit,h]

private theorem differ_comm {n : Nat} (a b : Table n) : a.differ b = b.differ a := by
  induction a with
  | leaf i => cases b with | leaf j => simp [Table.differ,eq_comm]
  | fork l r hl hr => cases b with | fork s t => simp [Table.differ,hl s,hr t]

private theorem differ_flip (n j : Nat) (x : Row) (f : Row → Nat) (h : n≤j) :
    (tab n x f).differ (tab n (flipBit x j) f) =
      sumx n x (fun u => (decide (f (flipBit u j) ≠ f u)).toNat) := by
  induction n generalizing x with
  | zero =>
    by_cases eq : f (flipBit x j)=f x <;> simp [tab,sumx,Table.differ,eq,Ne.symm]
  | succ n ih =>
    simp only [tab,sumx,Table.differ,write_flip_comm _ n j _ (by omega), ih _ (by omega)]

theorem changes_tab (n : Nat) (x : Row) (f : Row → Nat) :
    (tab n x f).changes =
      sumx n x (fun u => total n (fun j => (decide (f (flipBit u j) ≠ f u)).toNat)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have left := differ_flip n n (write x n false) f (Nat.le_refl n)
    have right := differ_flip n n (write x n true) f (Nat.le_refl n)
    rw [flip_write_same] at left right
    change (tab n (write x n true) f).differ (tab n (write x n false) f) = _ at right
    rw [differ_comm] at right
    simp only [tab,Table.changes,ih,sumx,total,sumx_add]
    change (tab n (write x n false) f).differ (tab n (write x n true) f) = _ at left
    omega

end CubeBoundary

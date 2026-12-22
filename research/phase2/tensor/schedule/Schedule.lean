import Ruliology.CellularAutomata.Rule30EdgeLocation
import Ruliology.CellularAutomata.Rule30SeedLeftSide

/-!
A one-slip deadline from kit theorems and the conversion of a local
multiplicity bound into a four-slip deadline. The finite eastern calculation
is external. Its precise input to the last theorem is LocalFour.
-/

namespace Ruliology.CellularAutomata.Schedule

open Rule30Diagonals Rule30Jen Rule30FourLeftSides Rule30FourFrontsBase
open Rule30FourFronts Rule30SeedLeftSide Rule30EdgeLocation

private theorem high (j k : Nat) (hj : 58288 ≤ j) (hk : j ≤ k) (hu : k ≤ 87866) :
    F wdA0 j + k ≤ F wdA0 k + j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j = k+1
    · subst j; exact Nat.le_refl _
    have ht := ih (by omega) (by omega)
    have hb := bA0_high k (by omega) (by omega)
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [F_black wdA0 l hb]
    omega

/-- The staggered ages in EdgeLocation are covered by the two A0 front bounds. -/
theorem front : Settled 87866 16 176968 := by
  intro i v hi hu age
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i = (j : Int) := ⟨i.toNat, by omega⟩
  change D j (v+16) = D j v
  by_cases h : j ≤ 58288
  · rw [seed_low (v+16) (by omega) h, seed_low v (by omega) h]
    exact Sp_add_mul A0_return j v 1
  · have q := high j 87866 (by omega) (by omega) (by omega)
    rw [FA0_87866] at q
    exact (seed_eq_A0_from_F (j:=j) (t:=v) (by omega) (by omega) 1).2

def Tail (T : Nat) : Prop :=
  ∀ t ≥ T, cell t 0 = false ↔ ∃ k : Nat, t = T + 4*k

def Slip (T k : Nat) : Prop :=
  cell (T+4*k) 1 ≠ cell (T+4*(k+28)) 1

/-- No eastern graph input. The endpoint is the first of the two ticks. -/
theorem one {T a : Nat} (h : Tail T) (ha : T ≤ a) (old : 176968 ≤ a+112) :
    ∃ k, a ≤ T+4*k ∧ T+4*k+87724 ≤ 2*a ∧ Slip T k := by
  have matchC (j : Nat) : cell (a+112+j) 0 = cell (a+j) 0 := by
    have e := h (a+112+j) (by omega)
    have f := h (a+j) (by omega)
    have same : cell (a+112+j) 0 = false ↔ cell (a+j) 0 = false := by
      rw [e,f]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k-28,by omega⟩
      · rintro ⟨k,hk⟩
        exact ⟨k+28,by omega⟩
    cases u : cell (a+112+j) 0 <;> cases v : cell (a+j) 0 <;> simp [u,v] at same ⊢
  obtain ⟨i,hi,_,white,flip,_⟩ := white_witness (u:=a) (s:=a+112)
    (by decide : 0 < 16) (by omega) (settled_later front old) (by omega) (fun i _ => matchC i)
  obtain ⟨k,hk⟩ := (h (a+i) (by omega)).mp white
  refine ⟨k, by omega, by omega, ?_⟩
  unfold Slip
  rw [← hk, show T+4*(k+28)=a+112+i by omega]
  exact Ne.symm flip

/-- The finite calculation is used only through this proposition.
It starts once the preceding 300 comparison dates lie in A. -/
def LocalFour (T : Nat) : Prop :=
  ∀ k, 31+300 ≤ k → Slip T k →
    ∃ i j l m, k ≤ i+300 ∧ i<j ∧ j<l ∧ l<m ∧ m ≤ k+300 ∧
      Slip T i ∧ Slip T j ∧ Slip T l ∧ Slip T m

theorem four {T a : Nat} (h : Tail T) (ha : T+124 ≤ a) (old : 175656 ≤ a)
    (localFour : LocalFour T) :
    ∃ i j l m, a ≤ T+4*i ∧ i<j ∧ j<l ∧ l<m ∧ T+4*m+84124 ≤ 2*a ∧
      Slip T i ∧ Slip T j ∧ Slip T l ∧ Slip T m := by
  obtain ⟨k,hk,lim,hs⟩ := one (a:=a+1200) h (by omega) (by omega)
  obtain ⟨i,j,l,m,lo,ij,jl,lm,hi,u,v,w,x⟩ := localFour k (by omega) hs
  exact ⟨i,j,l,m,by omega,ij,jl,lm,by omega,u,v,w,x⟩

end Ruliology.CellularAutomata.Schedule

import CubeRotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-! Identify fair Boolean completions of a physical cone with ordinary
finite functions, so independent draws can be counted by equivalences. -/
namespace CubeFin
open CubeBoundary (Row points points_spec points_nodup points_sum sumx)

def extend {n : Nat} (b : Fin n → Bool) (i : Nat) : Bool :=
  if h : i<n then b ⟨i,h⟩ else false

theorem sumx_fin (n : Nat) (f : Row → Nat) :
    sumx n (fun _ => false) f = ∑ b : Fin n → Bool, f (extend b) := by
  classical
  let x : Row := fun _ => false
  have inj : Function.Injective (@extend n) := by
    intro a b h
    funext i
    simpa [extend,i.isLt] using congrFun h i.val
  have same : (points n x).toFinset = Finset.univ.image (@extend n) := by
    ext u
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro mem
      have outside := (points_spec n x u).1 mem
      refine ⟨fun i => u i.val,?_⟩
      funext i
      by_cases lt : i<n
      · simp [extend,lt]
      · simpa [extend,lt,x] using (outside i (by omega)).symm
    · rintro ⟨b,rfl⟩
      exact (points_spec n x _).2 (fun i hi => by simp [extend,x,show ¬i<n by omega])
  change sumx n x f = _
  rw [←points_sum,←List.sum_toFinset f (points_nodup n x),same,
      Finset.sum_image (fun _ _ _ _ eq => inj eq)]

end CubeFin

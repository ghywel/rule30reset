import Speed

/-! The ten-site test occurs in the ordinary single seed. -/
namespace Rifts
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private def row : Nat → Nat
  | 0 => 1
  | t+1 => let x := row t; (x <<< 2) ^^^ ((x <<< 1) ||| x)

private theorem bits (t i : Nat) : cell t ((i:Int)-t) = (row t).testBit i := by
  induction t generalizing i with
  | zero =>
    rw [row,show 1=(2:Nat)^0 by decide,Nat.testBit_two_pow,cell]
    simp; omega
  | succ t ih =>
    rw [cell,row,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    have h (k : Nat) : cell t ((i:Int)-t-k) =
        (decide (i≥k) && (row t).testBit (i-k)) := by
      by_cases g : i≥k
      · rw [← ih,show (i:Int)-t-k=((i-k:Nat):Int)-t by omega]; simp [g]
      rw [cell_eq_false_of_lt _ _ (by omega)]; simp [g]
    rw [show (i:Int)-(t+1:Nat)-1=i-t-(2:Nat) by omega, show (i:Int)-(t+1:Nat)+1=i-t by omega,
        show (i:Int)-(t+1:Nat)=i-t-(1:Nat) by omega,h 2,h 1,ih]
    rfl

set_option maxRecDepth 10000 in
theorem observed : ∀ i, -7 ≤ i → i < 3 → cell 132 i = W (i+36) := by
  have h : ∀ v : Fin 10, (row 132).testBit (v.val+125) = W (v.val+29 : Int) := by
    decide +kernel
  intro i a b
  let v : Fin 10 := ⟨(i+7).toNat,by omega⟩
  have hv : (v.val:Int) = i+7 := by unfold v; simp; omega
  have e := bits 132 (v.val+125)
  rw [show ((v.val+125:Nat):Int)-(132:Nat)=i by omega,h v,show (v.val:Int)+29=i+36 by omega] at e
  exact e

/-- This much is decided before seeing anything of row 132 outside positions −7 through 2. -/
theorem example_seed (x : Row) (h : ∀ i, -7 ≤ i → i < 3 → x i = cell 132 i) :
    evol x 6 0 = true ∧ evol x 7 0 = false :=
  centre_pair x (fun i a b => (h i a b).trans (observed i a b))


private def film (a b c d e f : Bool) (j : Int) :=
  if j = 0 then a else if j = 3 then b else if j = 4 then c else
    if j = 5 then d else if j = 6 then e else if j = 7 then f else W (j+36)

set_option maxRecDepth 10000 in
private theorem all_cases : ∀ a b c d e f : Bool,
    evol (film a b c d e f) 6 0 = true ∧ evol (film a b c d e f) 7 0 = false := by
  decide +kernel

/-- Even the earlier centre bit itself may be erased. -/
theorem nine (x : Row) (h : ∀ i, -7 ≤ i → i < 3 → i ≠ 0 → x i = cell 132 i) :
    evol x 6 0 = true ∧ evol x 7 0 = false := by
  let y := film (x 0) (x 3) (x 4) (x 5) (x 6) (x 7)
  have eq : ∀ t : Nat, t ≤ 7 → evol x t 0 = evol y t 0 := by
    intro t ht
    apply Rule30LightCone.evol_window
    intro q lo hi
    unfold y film
    split <;> try (rename_i a; rw [a])
    split <;> try (rename_i a; rw [a])
    split <;> try (rename_i a; rw [a])
    split <;> try (rename_i a; rw [a])
    split <;> try (rename_i a; rw [a])
    split <;> try (rename_i a; rw [a])
    exact (h q (by omega) (by omega) (by omega)).trans (observed q (by omega) (by omega))
  rw [eq 6 (by decide),eq 7 (by decide)]
  exact all_cases _ _ _ _ _ _

end Rifts

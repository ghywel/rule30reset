module
public import EntryStreams

/-!
# An actual false match for 0111 on a different Rule 30 orbit

Four rows on a ring of seven cells, extended periodically to the line.
The centre alternates. Its eastern neighbour is mixed. The one-row
test nevertheless accepts a repeated 0111 from tick zero.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Wrong
open Rule30Jen Rule30EntryStreams Rule30Realization

def code (j : Nat) : Nat :=
  if j=0 then 97 else if j=1 then 50 else if j=2 then 95 else 64

def row (t : Nat) (i : Int) : Bool := (code (t%4)).testBit (i%7).toNat
def trial (t : Nat) : Bool := decide (t%4 ≠ 0)

private theorem tab : ∀ t : Fin 4, ∀ i : Fin 7,
    row (t.val+1) i.val = rule (row t.val ((i.val:Int)-1))
      (row t.val i.val) (row t.val ((i.val:Int)+1)) := by decide +kernel

theorem valid (t : Nat) (i : Int) :
    row (t+1) i = rule (row t (i-1)) (row t i) (row t (i+1)) := by
  have h := tab ⟨t%4,by omega⟩ ⟨(i%7).toNat,by omega⟩
  dsimp only [row] at h ⊢
  rw [show ((i%7).toNat : Int) = i%7 by omega,
      show (i%7)%7 = i%7 by omega,show (i%7-1)%7=(i-1)%7 by omega,
      show (i%7+1)%7=(i+1)%7 by omega,show (t%4+1)%4=(t+1)%4 by omega,
      Nat.mod_mod] at h
  exact h

theorem orbit (t : Nat) : evol (row 0) t = row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [evol,ih]
    exact (valid t i).symm

theorem passes (t : Nat) :
    reading (trial (t+2)) (evol (row 0) t) = (trial t ^^ trial (t+1)) := by
  rw [orbit]
  have small : ∀ i : Fin 4,
      reading (trial (i.val+2)) (row i.val) = (trial i.val ^^ trial (i.val+1)) := by
    decide +kernel
  have h := small ⟨t%4,by omega⟩
  have same : row (t%4) = row t := by funext i; simp only [row,Nat.mod_mod]
  simp only [same] at h
  simpa only [trial,show (t%4+2)%4=(t+2)%4 by omega,
    show (t%4+1)%4=(t+1)%4 by omega,Nat.mod_mod] using h

theorem falseMatch (n : Nat) :
    evol (row 0) (4*n) 0 ≠ trial (4*n) ∧
    evol (row 0) (4*n) 1 ≠ evol (row 0) (4*n+1) 1 := by
  rw [orbit,orbit]
  unfold row trial
  rw [show (4*n)%4=0 by omega,show (4*n+1)%4=1 by omega]
  decide

end Ruliology.CellularAutomata.Rule30Wrong

module

public import Three

/-!
# Which columns supply the first interruption?

Start at the last row t on the travelling pattern. The answer counts
outgoing transitions from t, so offset zero means the event into t+1.
True in the output marks an empty, with entries in W, C, E order.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen

def emptyMask (a b : Triple) : Triple :=
  (!(a.1 || b.1), !(a.2.1 || b.2.1), !(a.2.2 || b.2.2))

def FirstEmpty (x : History) (t : Nat) (j : Int) (z : Nat × Triple) : Prop :=
  Band x t j z.1 ∧ z.2 ≠ (false,false,false) ∧
    emptyMask (triple x (t+z.1) j) (triple x (t+z.1+1) j) = z.2

/-- p is the phase of W on row t. h and k are three and two sites
west of W on that row. Only phase 2 on the next row needs eastNext. -/
def finish (p : Nat) (eastChanged h k eastNext : Bool) : Nat × Triple :=
  if eastChanged then (0,false,false,true)
  else match (p+2)%5 with
    | 0 | 1 => (0,true,false,false)
    | 2 => (1,k,true,!eastNext)
    | 3 => (1,false,true,false)
    | _ => (2,!k && h,!k,true)

private def checked (a b c d : Triple) (z : Nat × Triple) : Bool :=
  (z.2 != (false,false,false)) &&
    match z.1 with
    | 0 => emptyMask a b == z.2
    | 1 => active a b && emptyMask b c == z.2
    | 2 => active a b && active b c && emptyMask c d == z.2
    | _ => false

private def test (p : Nat) (h k l f g v : Bool) : Bool :=
  let a := motif p
  let w := rule l a.1 a.2.1
  let m := rule a.1 a.2.1 a.2.2
  let e := rule a.2.1 a.2.2 f
  let b := (w,m,e)
  let k' := rule h k l
  let l' := rule k l a.1
  let f' := rule a.2.2 f g
  let y := rule l' w m
  let z := rule w m e
  let r := rule m e f'
  let c := (y,z,r)
  let d := (rule (rule k' l' w) y z, rule y z r, rule z r (rule e f' v))
  (b == motif (p+2)) || checked a b c d (finish p (xor e (bit (p+4))) h k r)

set_option maxHeartbeats 1600000 in
private theorem finite : ∀ (p : Fin 5) (h k l f g v : Bool), test p h k l f g v = true := by
  decide +kernel

private theorem every (p : Nat) (h k l f g v : Bool) : test p h k l f g v = true := by
  have t := finite ⟨p%5,by omega⟩ h k l f g v
  have b (i : Nat) : bit (p%5+i) = bit (p+i) := by
    unfold bit
    rw [show (p%5+i)%5 = (p+i)%5 by omega]
  simp only [test,motif,finish,b,show bit (p%5) = bit p by simp [bit],
    show (p%5+2)%5 = (p+2)%5 by omega, Nat.add_assoc] at t ⊢
  exact t

variable {x : History} {t p : Nat} {j : Int}

private theorem read_checked {z : Nat × Triple}
    (h : checked (triple x t j) (triple x (t+1) j) (triple x (t+2) j)
      (triple x (t+3) j) z = true) : FirstEmpty x t j z := by
  obtain ⟨n,m⟩ := z
  rcases n with _ | _ | _ | _
  · simp [checked] at h
    exact ⟨by intro i hi; simp at hi,h.1,h.2⟩
  · simp [checked] at h
    refine ⟨?_,h.1,h.2.2⟩
    intro i hi
    have : i=0 := by change i<1 at hi; omega
    subst i
    exact h.2.1
  · simp [checked] at h
    refine ⟨?_,h.1,h.2.2⟩
    intro i hi
    have : i=0 ∨ i=1 := by change i<2 at hi; omega
    rcases this with u|u <;> subst i
    · exact h.2.1.1
    · exact h.2.1.2
  · simp [checked] at h

/-- After the first departure the exact first interruption follows within
two more transitions. Any eastern departure wins even in a tie. -/
theorem first_exit (law : Law x) (start : triple x t j = motif p)
    (exit : triple x (t+1) j ≠ motif (p+2)) :
    FirstEmpty x t j (finish p (xor (x (t+1) (j+2)) (bit (p+4)))
      (x t (j-3)) (x t (j-2)) (x (t+2) (j+2))) := by
  apply read_checked
  have u := every p (x t (j-3)) (x t (j-2)) (x t (j-1)) (x t (j+3))
    (x t (j+4)) (x (t+1) (j+4))
  have e := (show (triple x (t+1) j == motif (p+2)) = false from by simpa)
  unfold Law at law
  simp only [test, ←start, triple, law, show j-1-1=j-2 by omega,show j-2-1=j-3 by omega,
    show j-2+1=j-1 by omega, Int.sub_add_cancel, Int.add_sub_cancel,
    show j+2-1=j+1 by omega,show j+3-1=j+2 by omega,show j+4-1=j+3 by omega,
    show j+1+1=j+2 by omega,show j+2+1=j+3 by omega,show j+3+1=j+4 by omega,
    show j+4+1=j+5 by omega] at u e ⊢
  rw [e,Bool.false_or] at u
  exact u

end Ruliology.CellularAutomata.Rule30EventWords

module
public import Wave
public import Finish

/-!
# The three observed histories need not settle the winner

With W at zero, two finite rows differing only at −n agree on the three
columns up to and including row n−1. Both have their first interruption
on the transition from n to n+1. In one it is W alone, in the other C
alone. This works for any positive n.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization EastClock

private def patch (n : Nat) (p : Int) (b : Bool) (i : Int) : Bool :=
  if -(n:Int)-1 ≤ i ∧ i ≤ (n:Int)+3 then
    xor (decide (i = -(n:Int)-1 ∨ (i = -(n:Int) ∧ b=true))) (wave (p+i))
  else false

private def depth (n : Nat) (b : Bool) : Int := if b then n else (n:Int)+1

private theorem front (n : Nat) (p : Int) (b : Bool) (t : Nat) (i : Int)
    (lo : (t:Int)-depth n b ≤ i) (hi : i+t ≤ (n:Int)+3) :
    evol (patch n p b) t i =
      xor (decide (i = (t:Int)-depth n b)) (wave (p+2*t+i)) := by
  induction t generalizing i with
  | zero =>
    have hin : -(n:Int)-1 ≤ i ∧ i ≤ (n:Int)+3 := by
      unfold depth at lo; split at lo <;> omega
    have hx : (i = -(n:Int)-1 ∨ (i = -(n:Int) ∧ b=true)) ↔ i = (0:Nat)-depth n b := by
      cases b <;> simp [depth] at * <;> omega
    simp only [evol,patch,hin,true_and,↓reduceIte,hx,Int.natCast_zero,Int.mul_zero,Int.add_zero]
  | succ t ih =>
    rw [evol,ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]
    have ne₀ : i ≠ (t:Int)-depth n b := by omega
    have ne₁ : i+1 ≠ (t:Int)-depth n b := by omega
    have iff : i-1 = (t:Int)-depth n b ↔ i = ((t+1:Nat):Int)-depth n b := by omega
    rw [show p+2*((t+1:Nat):Int)+i=p+2*t+i+2 by omega,wave_step]
    simp only [ne₀,ne₁,iff,decide_false,Bool.false_xor,show p+2*t+(i-1)=p+2*t+i-1 by omega,
      show p+2*t+(i+1)=p+2*t+i+1 by omega,rule,Bool.xor_assoc]

private def stamp (p : Int) : Triple := (wave p,wave (p+1),wave (p+2))

private theorem common (n t : Nat) (p : Int) (b : Bool) (a : t<n) :
    triple (evol (patch n p b)) t 0 = stamp (p+2*t) := by
  have lo : (t:Int)-depth n b < 0 := by unfold depth; split <;> omega
  simp only [triple,stamp,Int.zero_add]
  rw [front _ _ _ _ 0 (by omega) (by omega), front _ _ _ _ 1 (by omega) (by omega),
    front _ _ _ _ 2 (by omega) (by omega)]
  simp [show 0 ≠ (t:Int)-depth n b by omega, show 1 ≠ (t:Int)-depth n b by omega,
    show 2 ≠ (t:Int)-depth n b by omega]

private theorem on_last (n : Nat) (p : Int) (b : Bool) (ph : (p+2*n)%5=3) :
    triple (evol (patch n p b)) n 0 = (b,false,true) := by
  have lo : (n:Int)-depth n b ≤ 0 := by unfold depth; split <;> omega
  simp only [triple,Int.zero_add]
  rw [front _ _ _ _ 0 (by omega) (by omega), front _ _ _ _ 1 (by omega) (by omega),
    front _ _ _ _ 2 (by omega) (by omega)]
  have f : wave (p+2*n) = false := by simp [wave,ph]
  have g : wave (p+2*n+1) = false := by simp [wave,show (p+2*n+1)%5=4 by omega]
  have h : wave (p+2*n+2) = true := by simp [wave,show (p+2*n+2)%5=0 by omega]
  cases b <;> simp [f,g,h,depth] <;> omega

private theorem no_empty (p : Int) : (wave p || wave (p+2)) = true := by
  simp only [wave,Bool.or_eq_true,decide_eq_true_eq]
  omega

private theorem up_to (n : Nat) (p : Int) (b : Bool) (ph : (p+2*n)%5=3) :
    Band (evol (patch n p b)) 0 0 n := by
  intro i hi
  rw [Nat.zero_add,common _ _ _ _ hi]
  by_cases stop : i+1=n
  · rw [stop,on_last _ _ _ ph]
    have h : (p+2*i)%5 = 1 := by omega
    simp [stamp,active,wave,h,show (p+2*i+1)%5=2 by omega]
  · rw [common _ _ _ _ (by omega),show p+2*((i+1:Nat):Int)=p+2*i+2 by omega]
    simp only [stamp,active,show p+2*i+2+1=p+2*i+1+2 by omega,no_empty,
      Bool.true_and]

private theorem fails (n : Nat) (p : Int) (b : Bool) (ph : (p+2*n)%5=3) :
    FirstEmpty (evol (patch n p b)) 0 0 (n,!b,b,false) := by
  refine ⟨up_to _ _ _ ph,by cases b <;> simp,?_⟩
  let x := evol (patch n p b)
  have z : x n 0 = b ∧ x n 1 = false ∧ x n 2 = true := by
    simpa only [triple,Int.zero_add,Prod.mk.injEq] using on_last n p b ph
  have c : x (n+1) 1 = !b := by
    have l : Law x := law_evol _
    rw [l, show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,z.1,z.2.1,z.2.2]
    cases b <;> rfl
  change emptyMask (triple x (0+n) 0) (triple x (0+n+1) 0) = _
  rw [Nat.zero_add,on_last _ _ _ ph]
  simp only [emptyMask,triple,Int.zero_add,c]
  cases b
  · have w : x (n+1) 0 = false := by
      unfold x
      rw [front n p false (n+1) 0 (by unfold depth; simp) (by omega)]
      simp [depth,wave]
      omega
    simp [w]
  · simp

/-- Even with the date of the first interruption known, the W,C,E
histories through n−1 leave disjoint possible answers for the event
into n+1. Both initial configurations have finite support. -/
theorem hidden_winner (n : Nat) (_pos : 0 < n) :
    ∃ r s : Int → Bool,
      (∀ i, i < -(n:Int)-1 ∨ (n:Int)+3 < i → r i = false ∧ s i = false) ∧
      (∀ i, i ≠ -(n:Int) → r i = s i) ∧ r (-(n:Int)) ≠ s (-(n:Int)) ∧
      (∀ t, t<n → triple (evol r) t 0 = triple (evol s) t 0) ∧
      FirstEmpty (evol r) 0 0 (n,true,false,false) ∧
      FirstEmpty (evol s) 0 0 (n,false,true,false) := by
  let p : Int := 3-2*n
  have ph : (p+2*n)%5=3 := by unfold p; omega
  refine ⟨patch n p false,patch n p true,?_,?_,?_,?_,fails n p false ph,fails n p true ph⟩
  · intro i h
    have out : ¬(-(n:Int)-1 ≤ i ∧ i ≤ (n:Int)+3) := by omega
    simp [patch,out]
  · intro i h
    simp [patch,h]
  · have ineq : -(n:Int)-1 ≤ -(n:Int) ∧ -(n:Int) ≤ (n:Int)+3 := by omega
    have neq : -(n:Int) ≠ -(n:Int)-1 := by omega
    simp [patch,ineq,neq]
  · intro t h
    rw [common _ _ _ _ h,common _ _ _ _ h]

end Ruliology.CellularAutomata.Rule30EventWords

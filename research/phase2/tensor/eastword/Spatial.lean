module
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
A finite trace forces any finite row block, uniformly over the initial row.
The left-foot argument is the finite version of the kit's genericity argument.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastWord
open Rule30Jen Rule30Realization

abbrev Row := Int → Bool

theorem cone {x y : Row} (n : Nat) (p : Int)
    (h : ∀ i, p-n ≤ i → i ≤ p+n → x i = y i) : evol x n p = evol y n p := by
  induction n generalizing p with
  | zero => exact h p (by omega) (by omega)
  | succ n ih =>
    rw [evol,evol,ih (p-1) (by intro i l r; apply h <;> omega),
      ih p (by intro i l r; apply h <;> omega),ih (p+1) (by intro i l r; apply h <;> omega)]

theorem foot {x y : Row} (n : Nat) (p : Int)
    (h : ∀ i, p-n < i → i ≤ p+n → x i = y i) :
    evol x n p = evol y n p ↔ x (p-n) = y (p-n) := by
  induction n generalizing p with
  | zero => simp [evol]
  | succ n ih =>
    have e : p-↑(n+1) = p-1-↑n := by omega
    rw [evol,evol,e,← ih (p-1) (by intro i l r; apply h <;> omega),
        cone (x:=x) (y:=y) n p (by intro i l r; apply h <;> omega),
        cone (x:=x) (y:=y) n (p+1) (by intro i l r; apply h <;> omega)]
    refine ⟨fun g => ?_,fun g => by rw [g]⟩
    exact (rule_left _ (evol y n p) (evol y n (p+1))).trans
      ((congrArg (fun a => xor a (evol y n p || evol y n (p+1))) g).trans
        (rule_left _ _ _).symm)

/-- At time j prescribe the n sites from j down to j-n+1. -/
theorem prescribe (r target : Row) (j n : Nat) :
    ∃ y : Row, (∀ p, 0 < p → y p = r p) ∧
      ∀ i : Nat, i < n → evol y j (↑j-i) = target (↑j-i) := by
  induction n with
  | zero => exact ⟨r,fun _ _ => rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨y,hy,out⟩ := ih
    by_cases ok : evol y j (↑j-n) = target (↑j-n)
    · refine ⟨y,hy,fun i hi => ?_⟩
      by_cases e : i = n
      · exact e.symm ▸ ok
      · exact out i (by omega)
    let z := fun p : Int => if p = -(n : Int) then !y p else y p
    have same (p : Int) (hp : -(n : Int) < p) : z p = y p :=
      ite_eq_right (by omega)
    refine ⟨z,fun p hp => (same p (by omega)).trans (hy p hp),fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      have ne : evol z j (↑j-n) ≠ evol y j (↑j-n) := by
        rw [Ne,foot j _ (fun i l _ => same i (by omega)),show (j : Int)-n-j= -↑n by omega]
        simp [z]
      cases hz : evol z j (↑j-n) <;> cases hy' : evol y j (↑j-n) <;>
        cases ht : target (↑j-n) <;> simp_all
    · exact (cone j _ (fun k l _ => same k (by omega))).trans (out i (by omega))

theorem shift (x : Row) (s n : Nat) (p : Int) :
    evol (evol x s) n p = evol x (s+n) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [show s+(n+1)=s+n+1 by omega,evol,evol,ih,ih,ih]

theorem recover {x y : Row} {n : Nat} (east : ∀ p, 0 < p → p ≤ 2*(n:Int) → x p = y p)
    (trace : ∀ k, k ≤ 2*n → evol x k 0 = evol y k 0) :
    ∀ p, -(2*(n:Int)) ≤ p → p ≤ 2*(n:Int) → x p = y p := by
  suffices aux : ∀ k : Nat, k ≤ 2*n → ∀ p, -(k:Int) ≤ p → p ≤ 2*(n:Int) → x p = y p by
    intro p lo hi
    exact aux (2*n) (by omega) p (by omega) hi
  intro k
  induction k with
  | zero =>
    intro hk p lo hi
    by_cases h : p=0
    · subst p
      exact trace 0 hk
    · exact east _ (by omega) hi
  | succ k ih =>
    intro hk p lo hi
    by_cases h : p = 0-↑(k+1)
    · rw [h]
      exact (foot (k+1) 0 (fun i l r => ih (by omega) i (by omega) (by omega))).mp (trace _ hk)
    · exact ih (by omega) p (by omega) hi

def Covers (x : Row) (a n : Nat) (w : Nat → Bool) : Prop :=
  ∀ i, i < n → evol x (a+i) 0 = w i

def Block (x : Row) (a j : Nat) (target : Row) : Prop :=
  ∀ p, -(j:Int) ≤ p → p ≤ (j:Int) → evol x a p = target p

theorem force_row (target : Row) (j : Nat) :
    ∃ w, ∀ (x : Row) (a : Nat), Covers x a (11*j+1) w → Block x (a+10*j) j target := by
  let r := fun p : Int => decide (p%2 = 0)
  obtain ⟨y,hy,out⟩ := prescribe r target j (2*j+1)
  let w := fun t => if t < 9*j then true else evol y (t-9*j) 0
  refine ⟨w,fun x a h => ?_⟩
  have stripe := Rule30FiniteBlackRuns.black_shield x 0 j a (fun i hi =>
    (h i (by omega)).trans (ite_eq_left hi))
  have east (p : Int) (l : 0<p) (u : p ≤ 2*(j:Int)) :
      evol x (a+9*j) p = y p := by
    rw [hy p l]
    let i := (p.toNat+1)/2
    have e := stripe i (by unfold i; omega) (by unfold i; omega)
    by_cases even : p%2=0
    · have eq : 0+2*(i:Int)=p := by unfold i; omega
      rw [eq] at e
      simpa [r,even] using e.2
    · have eq : 0+2*(i:Int)-1=p := by unfold i; omega
      rw [eq] at e
      simpa [r,even] using e.1
  have tr (k : Nat) (hk : k ≤ 2*j) : evol (evol x (a+9*j)) k 0 = evol y k 0 := by
    rw [shift,Nat.add_assoc,h (9*j+k) (by omega)]
    simp [w,show ¬ 9*j+k < 9*j by omega]
  intro p lo hi
  rw [show a+10*j=a+9*j+j by omega,← shift,cone j p
    (fun i l u => recover east tr i (by omega) (by omega))]
  have g := out ((j:Int)-p).toNat (by omega)
  rwa [show (j:Int)-↑((j:Int)-p).toNat=p by omega] at g

def Universal (x : Row) : Prop := ∀ (n : Nat) w, ∃ a, Covers x a n w

def DenseRows (x : Row) : Prop := ∀ (j : Nat) target, ∃ a, Block x a j target

theorem dense_iff (x : Row) : Universal x ↔ DenseRows x := by
  constructor
  · intro h j target
    obtain ⟨w,hw⟩ := force_row target j
    obtain ⟨a,ha⟩ := h (11*j+1) w
    exact ⟨a+10*j,hw x a ha⟩
  · intro h n w
    let r : Row := fun _ => false
    obtain ⟨a,ha⟩ := h n (conf r w)
    refine ⟨a,fun i hi => ?_⟩
    rw [← shift]
    exact (cone i 0 (fun p l u => ha p (by omega) (by omega))).trans ((realize r w).2 i)

theorem translate (r : Row) (p : Int) (i : Nat) (q : Int) :
    evol (fun k => r (k-p)) i q = evol r i (q-p) := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    rw [evol,evol,ih,ih,ih,show q-1-p=q-p-1 by omega,show q+1-p=q-p+1 by omega]

/-- Finite control at any fixed offset. The bound is deliberately uniform. -/
theorem force_column (p : Int) (n : Nat) (target : Nat → Bool) :
    ∃ w, ∀ (x : Row) (a : Nat), Covers x a (11*(n+p.natAbs)+1) w →
      ∀ i, i < n → evol x (a+10*(n+p.natAbs)+i) p = target i := by
  let r : Row := fun _ => false
  let j := n+p.natAbs
  obtain ⟨w,hw⟩ := force_row (fun k => conf r target (k-p)) j
  refine ⟨w, fun x a h i hi => ?_⟩
  have h' := hw x a h
  rw [← shift]
  have eq := cone i p (fun k l u => h' k (by unfold j; omega) (by unfold j; omega))
  rw [eq,translate,Int.sub_self]
  exact (realize r target).2 i

theorem late_word {x : Row} (h : Universal x) (p : Int) (n N : Nat) (target : Nat → Bool) :
    ∃ a, N ≤ a ∧ ∀ i, i < n → evol x (a+i) p = target i := by
  obtain ⟨w,hw⟩ := force_column p (n+N) target
  obtain ⟨a,ha⟩ := h (11*(n+N+p.natAbs)+1) w
  exact ⟨a+10*(n+N+p.natAbs),by omega,fun i hi => hw x a ha i (by omega)⟩

end Ruliology.CellularAutomata.Rule30EastWord

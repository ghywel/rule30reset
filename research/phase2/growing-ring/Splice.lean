module

public import Bridge

/-! A rightward translation between opposite checkerboards would also
give one on a finite perturbation of a single checkerboard. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Splice

open Rule30Realization Rule30CheckerboardLock Rule30CheckerboardPerturbationCones Rule30Bridge

def Glide (y : Row) (p : Nat) : Prop := ∀ i : Int, evol y p (i+p) = y i

def piece (y : Row) (d : Int) : Row := fun i => if i < d then y i else y (i-d)

private theorem cone (x y : Row) (t : Nat) (i : Int)
    (q : ∀ j, i-t ≤ j → j ≤ i+t → x j = y j) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact q i (by omega) (by omega)
  | succ t ih =>
    rw [evol,evol,ih (i-1) (fun j l r => q j (by omega) (by omega)),
      ih i (fun j l r => q j (by omega) (by omega)),
      ih (i+1) (fun j l r => q j (by omega) (by omega))]

private theorem odd (d : Int) (a : d%2=1) (i : Int) : cb (i-d) = !cb i := by
  rw [show i-d=(-d-1)+(i+1) by omega,cb_even_add _ (by omega),cb_add_one]

/-- Two identical joins an odd distance apart. For each output the whole
    dependency interval sees one unbroken copy of the original pattern. -/
theorem splice (y : Row) (p b d : Nat) (front : Front y)
    (tail : ∀ i, (b:Int) ≤ i → y i = !cb i)
    (hd : d%2 = 1) (far : b + 2*p + 2 ≤ d) (g : Glide y p) :
    Front (piece y d) ∧
    (∀ i, ((d+b:Nat):Int) ≤ i → piece y d i = cb i) ∧ Glide (piece y d) p := by
  have same : ∀ i, (b:Int) ≤ i → piece y d i = y (i+(-d:Int)) := by
    intro i u
    by_cases v : i < (d:Int)
    · rw [piece,ite_eq_left v,tail _ u,front.1 _ (by omega),
        show i+(-(d:Int))=i-d by omega,odd _ (by omega)]
    simp [piece,v,Int.sub_eq_add_neg]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [piece,ite_eq_left (by omega),front.1 _ hi]
  · simpa [piece,show 0 < d by omega,show 1 < (d:Int) by omega] using front.2
  · intro i hi
    rw [piece,ite_eq_right (by omega),tail _ (by omega),odd _ (by omega),Bool.not_not]
  intro i
  by_cases h : i < (b:Int)
  · rw [cone (piece y d) y p (i+p)
          (by intro j l r; rw [piece,ite_eq_left (by omega)]),
        g,piece,ite_eq_left (by omega)]
  rw [cone (piece y d) (shiftCfg (-d) y) p (i+p)
        (by intro j l r; exact same j (by omega)),
      evol_shift,show i+(p:Int)+(-d:Int)=i+(-d:Int)+p by omega,g,same _ (by omega)]

private theorem glides_twice {y : Row} {p : Nat} (g : Glide y p) : Glide y (p+p) := by
  have e : evol y p = shiftCfg (-p) y := by
    funext i
    have h := g (i+(-p:Int))
    rw [show i+(-p:Int)+p=i by omega] at h
    exact h
  intro i
  rw [Rule30CheckerboardPerturbationCones.evol_add,e,evol_shift,
    show i+((p+p:Nat):Int)+(-p:Int)=i+p by omega,g]

/-- The first defect of a locked predecessor would have to travel both
    four sites and one site per tick. -/
theorem glide_blocks_hit (y : Row) (p b : Nat) (pos : 0 < p)
    (tail : ∀ i, (b:Int) ≤ i → y i = cb i) (g : Glide y p) (t : Nat) : ¬ Hit y t := by
  rintro ⟨z,L,e,l⟩
  have q := glides_twice g
  let n := p+p
  have eq : shiftCfg n (evol z n) = z := by
    apply evol_unique_of_cb_right t _ _ b
    · rw [e]
      funext i
      rw [evol_shift,← Rule30CheckerboardPerturbationCones.evol_add,
          Nat.add_comm,Rule30CheckerboardPerturbationCones.evol_add,e]
      exact q i
    · intro i hi
      rw [evol_shift,← Rule30CheckerboardPerturbationCones.evol_add,
          Nat.add_comm,Rule30CheckerboardPerturbationCones.evol_add,e,q i]
      exact tail i (by omega)
  have zglide : evol z n = shiftCfg (-n) z := by
    funext i
    have h := congrFun eq (i+(-n:Int))
    rw [shiftCfg,show i+(-n:Int)+n=i by omega] at h
    exact h
  have late : Lock (evol z n) (L - (-n:Int)) := by
    rw [zglide]
    exact lock_shift (by unfold n; omega) l
  have d := (lock_front (lock_run z n _ late)).2
  rw [(lock_front l).1 _ (by unfold n; omega)] at d
  revert d
  cases cb (L - (-n:Int) - 4*n) <;> decide

/-- Conditional on entry for finite perturbations only, covering both phases. -/
theorem no_glide_of_entry (entry : ∀ k, SparseLocks k) (y : Row) (p b : Nat)
    (pos : 0 < p) (front : Front y)
    (tail : (∀ i, (b:Int) ≤ i → y i = cb i) ∨ (∀ i, (b:Int) ≤ i → y i = !cb i)) :
    ¬ Glide y p := by
  intro g
  have finite_case : ∀ z : Row, ∀ w : Nat, Front z → (∀ i, (w:Int) ≤ i → z i = cb i) →
      Glide z p → False := by
    intro z w f a h
    obtain ⟨t,r⟩ := entry (wt z w) z w f a (Nat.le_refl _)
    exact glide_blocks_hit z p w pos a h t r
  rcases tail with a|a
  · exact finite_case y b front a g
  let d := 2*b+2*p+3
  obtain ⟨f,u,v⟩ := splice y p b d front a (by unfold d; omega) (by unfold d; omega) g
  exact finite_case _ _ f u v

end Ruliology.CellularAutomata.Rule30Splice

module
public import Rain

/-!
# Two-tick counts by extra life after birth

With parent x, child y and grandchild z, put the three classes of newborns
in y at their actual sites j. Count 001, 101 and disappearing 101 at the
middle site j−1. In this alignment all three balances hold at each site.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Counts
open Rule30Jen Rule30Realization Rule30Census Rule30Twins Rule30Rain

/-- The newborn is preceded in y by a black site. -/
def J0 (x : Row) (j : Int) : Bool :=
  born x (child x) j && child x (j-1)

/-- The newborn is preceded in y by 00. -/
def J1 (x : Row) (j : Int) : Bool :=
  born x (child x) j && !child x (j-1) && !child x (j-2)

/-- The newborn is preceded in y by 10. -/
def J2 (x : Row) (j : Int) : Bool :=
  born x (child x) j && !child x (j-1) && child x (j-2)

/-- The last black site before a 101 destroys the triple, giving 1101. -/
def lost (x : Row) (i : Int) : Bool := x (i-2) && gap x i

theorem lost_iff (x : Row) (i : Int) :
    lost x i = true ↔ gap x i = true ∧ gap (child x) i = false := by
  unfold lost gap child
  rw [show i-1-1=i-2 by omega,show i-1+1=i by omega,
      show i+1-1=i by omega,show i+1+1=i+2 by omega]
  cases x (i-2) <;> cases x (i-1) <;> cases x i <;>
    cases x (i+1) <;> cases x (i+2) <;> decide

private theorem survival {y : Row} {j : Int} (h : y j = true) :
    child y j = true ↔ y (j-1) = false := by
  rw [child,h]
  cases y (j-1) <;> cases y (j+1) <;> decide

theorem zero_extra (x : Row) (j : Int) :
    J0 x j = true ↔ born x (child x) j = true ∧ child (child x) j = false := by
  rw [J0,Bool.and_eq_true]
  apply and_congr_right
  intro b
  simp only [born,Bool.and_eq_true] at b
  have s := survival b.2
  cases h : child x (j-1) <;> simp [h] at s ⊢ <;> simp [s]

theorem one_extra (x : Row) (j : Int) :
    J1 x j = true ↔ born x (child x) j = true ∧
      child (child x) j = true ∧ child (child (child x)) j = false := by
  rw [J1,Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  apply and_congr_right
  intro b
  simp only [born,Bool.and_eq_true] at b
  rw [Bool.not_eq_true',Bool.not_eq_true',survival b.2]
  apply and_congr_right
  intro w
  have t := three_iff (child x) (j-2)
  rw [Stripe,show j-2+2=j by omega,Three,show j-2+1=j-1 by omega,b.2,w,
      (survival b.2).mpr w] at t
  simp only [true_and,and_true] at t
  simpa using not_congr t.symm

theorem two_or_more (x : Row) (j : Int) :
    J2 x j = true ↔ Rain x j := by
  have t := three_iff (child x) (j-2)
  rw [Stripe,show j-2+2=j by omega,show j-2+1=j-1 by omega] at t
  rw [J2,Rain,t,Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  apply and_congr_right
  intro b
  simp only [born,Bool.and_eq_true] at b
  simp only [b.2,and_true,Bool.not_eq_true']
  exact and_comm

theorem split (x : Row) (j : Int) :
    bit (born x (child x) j) = bit (J0 x j) + bit (J1 x j) + bit (J2 x j) := by
  unfold J0 J1 J2
  cases born x (child x) j <;> cases child x (j-1) <;> cases child x (j-2) <;> rfl

private theorem death (y : Row) (j : Int) : died y (child y) j = (y (j-1) && y j) := by
  unfold died child
  cases y (j-1) <;> cases y j <;> cases y (j+1) <;> rfl

theorem death_site (x : Row) (j : Int) :
    bit (died (child x) (child (child x)) j) =
    bit (bornLeft x (j-1)) + bit (J0 x j) := by
  rw [death]
  unfold bornLeft J0 born child
  rw [show j-1-1=j-2 by omega,show j-1+1=j by omega]
  cases x (j-2) <;> cases x (j-1) <;> cases x j <;> cases x (j+1) <;> rfl

theorem birth_site (x : Row) (j : Int) :
    bit (bornLeft (child x) (j-1)) = bit (lost x (j-1)) + bit (J1 x j) := by
  unfold bornLeft lost gap J1 born
  rw [show j-1-1=j-2 by omega,show j-1+1=j by omega,show j-1-2=j-3 by omega]
  unfold child
  rw [show j-2-1=j-3 by omega,show j-2+1=j-1 by omega,
      show j-1-1=j-2 by omega,show j-1+1=j by omega]
  cases x (j-3) <;> cases x (j-2) <;> cases x (j-1) <;>
    cases x j <;> cases x (j+1) <;> rfl

theorem gap_site (x : Row) (j : Int) :
    bit (gap (child x) (j-1)) + bit (lost x (j-1)) = bit (gap x (j-1)) + bit (J2 x j) := by
  unfold lost gap J2 born
  rw [show j-1-1=j-2 by omega,show j-1+1=j by omega,show j-1-2=j-3 by omega]
  unfold child
  rw [show j-2-1=j-3 by omega,show j-2+1=j-1 by omega,
      show j-1-1=j-2 by omega,show j-1+1=j by omega]
  cases x (j-3) <;> cases x (j-2) <;> cases x (j-1) <;>
    cases x j <;> cases x (j+1) <;> rfl

/-- Fully local sums. A crop of newborns starting at a has its 001 and 101
statistics in the crop starting at a−1. No boundary conditions are used. -/
theorem crop (x : Row) (a : Int) (n : Nat) :
    count (born x (child x)) a n = count (J0 x) a n + count (J1 x) a n + count (J2 x) a n ∧
    count (died (child x) (child (child x))) a n = count (bornLeft x) (a-1) n + count (J0 x) a n ∧
    count (bornLeft (child x)) (a-1) n = count (lost x) (a-1) n + count (J1 x) a n ∧
    count (gap (child x)) (a-1) n + count (lost x) (a-1) n =
      count (gap x) (a-1) n + count (J2 x) a n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have first := split x (a+n)
    have second := death_site x (a+n)
    have third := birth_site x (a+n)
    have fourth := gap_site x (a+n)
    simp only [count,show a-1+↑n=a+n-1 by omega]
    omega

private theorem shifted (f : Row) (a : Int) (n : Nat) :
    count f (a-1) n + bit (f (a+n-1)) = count f a n + bit (f (a-1)) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count,show a-1+↑n=a+n-1 by omega,show a+↑(n+1)-1=a+n by omega]
    omega

private theorem padded_shift {x : Row} {a : Int} {n : Nat} (h : Padded x a n) :
    count (bornLeft x) (a-1) n = count (bornLeft x) a n ∧
    count (gap x) (a-1) n = count (gap x) a n ∧
    count (lost x) (a-1) n = count (lost x) a n := by
  have shift (f : Row) (test : ∀ i, x (i+1) = false → f i = false) :
      count f (a-1) n = count f a n := by
    have q := shifted f a n
    rw [test _ (h _ (by omega)),test _ (h _ (by omega))] at q
    exact Nat.add_right_cancel q
  exact ⟨shift _ (fun _ w => by simp [bornLeft,w]),shift _ (fun _ w => by simp [gap,w]),
    shift _ (fun _ w => by simp [lost,gap,w])⟩

/-- The three age classes partition the newborns in y. All deaths and
births in z and all 101s in y follow from the parent and these classes. -/
def Laws (x y z : Row) (a : Int) (n : Nat) : Prop :=
  count (born x y) a n = 2 * count (bornLeft x) a n ∧
  count (born x y) a n = count (J0 x) a n + count (J1 x) a n + count (J2 x) a n ∧
  count (died y z) a n = count (bornLeft x) a n + count (J0 x) a n ∧
  count (born y z) a n = 2 * (count (lost x) a n + count (J1 x) a n) ∧
  count (gap y) a n + count (lost x) a n = count (gap x) a n + count (J2 x) a n

theorem age_laws {x : Row} {a : Int} {n : Nat}
    (h : Padded x a n) (k : Padded (child x) a n) :
    Laws x (child x) (child (child x)) a n := by
  obtain ⟨s,d,b,g⟩ := crop x a n
  obtain ⟨u,v,w⟩ := padded_shift h
  obtain ⟨u',v',_⟩ := padded_shift k
  rw [u] at d
  rw [u',w] at b
  rw [v',w,v] at g
  have cx := census h
  have cy := census k
  unfold Census at cx cy
  exact ⟨by omega,s,d,by omega,g⟩

theorem seed_laws (t : Nat) :
    Laws (cell t) (cell (t+1)) (cell (t+2)) (-(t : Int)-2) (2*t+5) := by
  apply age_laws
  · intro i out
    exact seed_padded t i (by omega)
  · change Padded (cell (t+1)) _ _
    rw [show -(t : Int)-2 = -(↑(t+1) : Int)-1 by omega,show 2*t+5=2*(t+1)+3 by omega]
    exact seed_padded (t+1)

end Ruliology.CellularAutomata.Rule30Counts

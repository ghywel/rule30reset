module
public import Census
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Two newborns across a three-white gap

The ends of the gap in 10001 are born simultaneously, with a white site
between them. If the western newborn lives L ticks, the eastern one lives
exactly L+2. The proof follows the middle and eastern sites up to and
including the first white tick of each newborn.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Twins
open Rule30Jen Rule30Realization Rule30Census

/-- Both births are counted in the transition from parent x to child y. -/
def Twins (x y : Row) (i : Int) : Prop :=
  born x y i = true ∧ y (i+1) = false ∧ born x y (i+2) = true

/-- The three whites begin at i. -/
def GapThree (x : Row) (i : Int) : Prop :=
  x (i-1) = true ∧ x i = false ∧ x (i+1) = false ∧ x (i+2) = false ∧ x (i+3) = true

private theorem table (a b c d e : Bool) :
    ((!b && rule a b c) = true ∧ rule b c d = false ∧ (!d && rule c d e) = true) ↔
    (a = true ∧ b = false ∧ c = false ∧ d = false ∧ e = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem twins_iff (x : Row) (i : Int) : Twins x (child x) i ↔ GapThree x i := by
  unfold Twins GapThree born child
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,
      show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  exact table _ _ _ _ _

theorem evolution_iff (r : Row) (t : Nat) (i : Int) :
    Twins (evol r t) (evol r (t+1)) i ↔ GapThree (evol r t) i :=
  twins_iff (evol r t) i

/-- Exactly L black ticks starting at t, then white. There is no restriction on
the preceding tick. L = 0 just says that the site is white at t. -/
def Lasts (r : Row) (t : Nat) (i : Int) (L : Nat) : Prop :=
  (∀ k, k < L → evol r (t+k) i = true) ∧ evol r (t+L) i = false

/-- The pair 01 on the right persists throughout the black stretch on the left,
including the left site's first white tick. -/
theorem pair_persists {r : Row} {t : Nat} {i : Int}
    (b : evol r t (i+1) = false) (c : evol r t (i+2) = true)
    (n : Nat) (west : ∀ k, k < n → evol r (t+k) i = true) :
    evol r (t+n) (i+1) = false ∧ evol r (t+n) (i+2) = true := by
  induction n with
  | zero => exact ⟨b,c⟩
  | succ n ih =>
    obtain ⟨b',c'⟩ := ih (fun k hk => west k (by omega))
    rw [show t+(n+1) = t+n+1 by omega]
    constructor
    · rw [evol,show i+1-1=i by omega,show i+1+1=i+2 by omega,west n (by omega),b',c']
      rfl
    · rw [evol,show i+2-1=i+1 by omega,b',c']
      rfl

/-- Even an arbitrary 01 preceded by L black ticks at i has this delay.
At the first white tick on the left, 001 leads to ?11, then ??0. -/
theorem extra_two {r : Row} {t L : Nat} {i : Int}
    (b : evol r t (i+1) = false) (c : evol r t (i+2) = true)
    (west : Lasts r t i L) : Lasts r t (i+2) (L+2) := by
  obtain ⟨b',c'⟩ := pair_persists b c L west.1
  have b1 : evol r (t+L+1) (i+1) = true := by
    rw [evol,show i+1-1=i by omega,show i+1+1=i+2 by omega,west.2,b',c']
    rfl
  have c1 : evol r (t+L+1) (i+2) = true := by
    rw [evol,show i+2-1=i+1 by omega,b',c']
    rfl
  constructor
  · intro k hk
    by_cases le : k ≤ L
    · exact (pair_persists b c k (fun j hj => west.1 j (by omega))).2
    · rw [show t+k=t+L+1 by omega]
      exact c1
  · rw [show t+(L+2)=t+L+1+1 by omega,evol,show i+2-1=i+1 by omega,b1,c1]
    rfl

/-- For two births separated by a white child site, the eastern lifetime
is exactly two ticks longer whenever the western lifetime is finite. -/
theorem twin_lifetime {r : Row} {t L : Nat} {i : Int}
    (h : Twins (evol r t) (evol r (t+1)) i)
    (west : Lasts r (t+1) i L) : Lasts r (t+1) (i+2) (L+2) := by
  have east := h.2.2
  simp only [born,Bool.and_eq_true] at east
  exact extra_two h.2.1 east.2 west

theorem gap_lifetime {r : Row} {t L : Nat} {i : Int}
    (h : GapThree (evol r t) i)
    (west : Lasts r (t+1) i L) : Lasts r (t+1) (i+2) (L+2) :=
  twin_lifetime ((evolution_iff r t i).mpr h) west

/-- On the single seed, the kit excludes an infinite black tail at any site.
Every 10001 therefore produces two finite positive lifetimes. -/
theorem seed_twins {t : Nat} {i : Int} (h : GapThree (cell t) i) :
    ∃ L, 0 < L ∧ Lasts seed (t+1) i L ∧ Lasts seed (t+1) (i+2) (L+2) := by
  have row : evol seed t = cell t := funext (evol_seed t)
  have twins := (evolution_iff seed t i).mpr (by rw [row]; exact h)
  have finite : ∃ L, Lasts seed (t+1) i L := by
    apply Classical.byContradiction
    intro no
    have all (k : Nat) : evol seed (t+1+k) i = true := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        cases e : evol seed (t+1+k) i with
        | true => rfl
        | false => exact False.elim (no ⟨k,ih,e⟩)
    apply Rule30Prize.no_column_eventually_constant i
    refine ⟨t+1,true,fun s hs => ?_⟩
    have a := all (s-(t+1))
    rwa [show t+1+(s-(t+1)) = s by omega,evol_seed] at a
  obtain ⟨L,west⟩ := finite
  refine ⟨L,?_,west,twin_lifetime twins west⟩
  have b := twins.1
  have first := west.2
  by_cases z : L = 0
  · simp [born,z] at b first
    exact False.elim (Bool.false_ne_true (first.symm.trans b.2))
  · omega

end Ruliology.CellularAutomata.Rule30Twins

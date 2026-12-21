module
public import Twins

/-!
# How a 101 begins and how long its eastern cell lives

Index the triple by its western site i. A newborn at i+2 lasting at least
three ticks is exactly a new 101 at sites i through i+2. The five parent
bits at i−1 through i+3 determine which event occurred. All local laws
hold for arbitrary initial rows, with no boundary assumptions.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Rain
open Rule30Jen Rule30Realization Rule30Census Rule30Twins

def Stripe (x : Row) (i : Int) : Prop :=
  x i = true ∧ x (i+1) = false ∧ x (i+2) = true

/-- The five parent sites read 01100. -/
def PairEnd (x : Row) (i : Int) : Prop :=
  x (i-1) = false ∧ x i = true ∧ x (i+1) = true ∧ x (i+2) = false ∧ x (i+3) = false

/-- Two surviving endpoints and a white site in between. -/
def Kept (x y : Row) (i : Int) : Prop :=
  lived x y i = true ∧ quiet x y (i+1) = true ∧ lived x y (i+2) = true

/-- Survivor, death, birth from west to east. -/
def Transfer (x y : Row) (i : Int) : Prop :=
  lived x y i = true ∧ died x y (i+1) = true ∧ born x y (i+2) = true

/-- The site is black on x and the next two rows. -/
def Three (x : Row) (j : Int) : Prop :=
  x j = true ∧ child x j = true ∧ child (child x) j = true

/-- Birth followed by at least three consecutive black readings including birth. -/
def Rain (x : Row) (j : Int) : Prop :=
  born x (child x) j = true ∧ Three (child x) j

private theorem next_black {x : Row} {j : Int} (h : x j = true) :
    child x j = true ↔ x (j-1) = false := by
  rw [child,h]
  cases x (j-1) <;> cases x (j+1) <;> decide

/-- Three black readings beginning now are equivalent to a spatial 101 now. -/
theorem three_iff (x : Row) (i : Int) : Three x (i+2) ↔ Stripe x i := by
  have test (h : x (i+2) = true) : child x (i+2) = true ↔ x (i+1) = false := by
    rw [next_black h,show i+2-1=i+1 by omega]
  have test' (b : x (i+1) = false) (c : x (i+2) = true) :
      child (child x) (i+2) = true ↔ x i = true := by
    rw [next_black ((test c).mpr b),show i+2-1=i+1 by omega,child,
        show i+1-1=i by omega,show i+1+1=i+2 by omega,b,c]
    cases x i <;> decide
  constructor
  · rintro ⟨c,d,e⟩
    have b := (test c).mp d
    exact ⟨(test' b c).mp e,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨c,(test c).mpr b,(test' b c).mpr a⟩

/-- All four five-bit parents. The last two read 01010 and 01011. -/
theorem stripe_iff (x : Row) (i : Int) :
    Stripe (child x) i ↔ GapThree x i ∨ PairEnd x i ∨ (x (i-1) = false ∧ Stripe x i) := by
  unfold Stripe GapThree PairEnd child
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,
      show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;>
    cases x (i+2) <;> cases x (i+3) <;> decide

theorem transfer_iff (x : Row) (i : Int) :
    Transfer x (child x) i ↔ PairEnd x i := by
  unfold Transfer PairEnd lived died born child
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,
      show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;>
    cases x (i+2) <;> cases x (i+3) <;> decide

theorem kept_iff (x : Row) (i : Int) :
    Kept x (child x) i ↔ x (i-1) = false ∧ Stripe x i := by
  unfold Kept Stripe lived quiet child
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,
      show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;>
    cases x (i+2) <;> cases x (i+3) <;> decide

/-- The only event words producing the triple are BEB, LDB and LEL.
Here E is white to white. -/
theorem event_iff (x : Row) (i : Int) :
    Stripe (child x) i ↔
      Twins x (child x) i ∨ Transfer x (child x) i ∨ Kept x (child x) i := by
  rw [twins_iff,transfer_iff,kept_iff,stripe_iff]

/-- A birth of length at least three is exactly one of two parent patterns. -/
theorem rain_iff (x : Row) (i : Int) :
    Rain x (i+2) ↔ GapThree x i ∨ PairEnd x i := by
  rw [Rain,three_iff,stripe_iff]
  constructor
  · rintro ⟨b,g|p|⟨_,s⟩⟩
    · exact Or.inl g
    · exact Or.inr p
    · simp [born,s.2.2] at b
  · intro h
    have c := ((stripe_iff x i).mpr (h.imp_right Or.inl)).2.2
    have w : x (i+2) = false := h.elim (fun g => g.2.2.2.1) (fun p => p.2.2.2.1)
    exact ⟨by simp [born,w,c],h.imp_right Or.inl⟩

theorem rain_events (x : Row) (i : Int) :
    Rain x (i+2) ↔ Twins x (child x) i ∨ Transfer x (child x) i := by
  rw [twins_iff,transfer_iff,rain_iff]

theorem rain_start (x : Row) (i : Int) :
    Rain x (i+2) ↔ ¬ Stripe x i ∧ Stripe (child x) i := by
  rw [rain_iff,stripe_iff]
  constructor
  · intro h
    have w : x (i+2) = false := h.elim (fun g => g.2.2.2.1) (fun p => p.2.2.2.1)
    exact ⟨fun s => Bool.false_ne_true (w.symm.trans s.2.2),h.imp_right Or.inl⟩
  · rintro ⟨h,g|p|⟨_,s⟩⟩
    · exact Or.inl g
    · exact Or.inr p
    · exact False.elim (h s)

theorem evolution_iff (r : Row) (t : Nat) (i : Int) :
    (born (evol r t) (evol r (t+1)) (i+2) = true ∧
     evol r (t+1) (i+2) = true ∧ evol r (t+2) (i+2) = true ∧ evol r (t+3) (i+2) = true) ↔
    GapThree (evol r t) i ∨ PairEnd (evol r t) i :=
  rain_iff (evol r t) i

/-- In either origin, count the western life remaining from the new 101 onward. -/
theorem rain_lifetime {r : Row} {t L : Nat} {i : Int}
    (h : Rain (evol r t) (i+2)) (west : Lasts r (t+1) i L) :
    Lasts r (t+1) (i+2) (L+2) := by
  have s : Stripe (evol r (t+1)) i := ((rain_start _ _).mp h).2
  exact extra_two s.2.1 s.2.2 west

/-- The starts of two overlapping 101s have exactly one parent, 0110001. -/
theorem double_iff (x : Row) (i : Int) :
    (Rain x (i+2) ∧ Rain x (i+4)) ↔ PairEnd x i ∧ GapThree x (i+2) := by
  rw [show i+4=i+2+2 by omega,rain_iff,rain_iff]
  constructor
  · rintro ⟨a|a,b|b⟩
    · have w := b.2.2.1
      rw [show i+2+1=i+3 by omega,a.2.2.2.2] at w
      contradiction
    · exact False.elim (Bool.false_ne_true (a.2.2.2.1.symm.trans b.2.1))
    · exact ⟨a,b⟩
    · exact False.elim (Bool.false_ne_true (a.2.2.2.1.symm.trans b.2.1))
  · exact fun ⟨a,b⟩ => ⟨Or.inr a,Or.inl b⟩

theorem no_three_starts (x : Row) (i : Int) (a : Rain x (i+2)) (b : Rain x (i+4)) :
    ¬ Rain x (i+6) := by
  intro c
  have g := ((double_iff x i).mp ⟨a,b⟩).2
  rw [show i+4=i+2+2 by omega] at b
  rw [show i+6=i+2+4 by omega] at c
  have p := ((double_iff x (i+2)).mp ⟨b,c⟩).1
  exact Bool.false_ne_true (g.2.1.symm.trans p.2.1)

theorem no_LL (x : Row) (i : Int) (h : lived x (child x) i = true) :
    lived x (child x) (i+1) = false := by
  rw [survives] at h ⊢
  rw [start,show i+1-1=i by omega]
  simp only [start,Bool.and_eq_true] at h
  simp [h.2]

theorem bb_iff (x : Row) (i : Int) :
    (born x (child x) i = true ∧ born x (child x) (i+1) = true) ↔
    x (i-1) = true ∧ x i = false ∧ x (i+1) = false ∧ x (i+2) = true := by
  unfold born child
  rw [show i+1-1=i by omega,show i+1+1=i+2 by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> cases x (i+2) <;> decide

theorem bb_lived (x : Row) (i : Int) (a : born x (child x) i = true)
    (b : born x (child x) (i+1) = true) : lived x (child x) (i+2) = true := by
  have g := (bb_iff x i).mp ⟨a,b⟩
  rw [survives,start,show i+2-1=i+1 by omega,g.2.2.1,g.2.2.2]
  rfl

theorem no_BBB (x : Row) (i : Int) (a : born x (child x) i = true)
    (b : born x (child x) (i+1) = true) : born x (child x) (i+2) = false := by
  have g := (bb_iff x i).mp ⟨a,b⟩
  simp [born,g.2.2.2]

private theorem adjacent_died {x : Row} {i : Int} (l : x i = true) (r : x (i+1) = true) :
    died x (child x) (i+1) = true := by
  rw [died,child,show i+1-1=i by omega,l,r]
  rfl

/-- Adjacent births force a survivor immediately to their right. The eastern
newborn and this survivor both die in the next transition. -/
theorem bb_deaths (x : Row) (i : Int) (a : born x (child x) i = true)
    (b : born x (child x) (i+1) = true) :
    died (child x) (child (child x)) (i+1) = true ∧
    died (child x) (child (child x)) (i+2) = true := by
  have c := bb_lived x i a b
  simp only [born,lived,Bool.and_eq_true] at a b c
  have d := adjacent_died b.2 (show child x (i+1+1) = true by
    rw [show i+1+1=i+2 by omega]
    exact c.2)
  rw [show i+1+1=i+2 by omega] at d
  exact ⟨adjacent_died a.2 b.2,d⟩

end Ruliology.CellularAutomata.Rule30Rain

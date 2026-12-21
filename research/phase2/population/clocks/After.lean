module
public import Clocks
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# The first tick after a black countdown expires

For a black stretch of length L at j, the west neighbour on the first
white tick is an initial bit at j−L−1 flipped ceil(L/2) times. One more
tick reads that bit and the eastern neighbour. Nine or more black ticks
force the latter neighbour white by the kit's nine-black theorem.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30After
open Rule30Jen Rule30Realization Rule30Census Rule30Twins Rule30Clocks

variable {r : Row} {t n : Nat} {j : Int}

private theorem pair (h : Lasts r t j (n+2)) :
    evol r t (j-1) = false ∧ evol r t j = true := by
  have b : evol r t j = true := h.1 0 (by omega)
  have a := h.1 1 (by omega)
  rw [evol,b] at a
  refine ⟨?_,b⟩
  cases w : evol r t (j-1) <;> simp [w,rule] at a ⊢

/-- Converse to extra_two. The two-tick reduction also applies to
infinite initial rows with no a priori countdown at j−2. -/
theorem shorter (h : Lasts r t j (n+2)) : Lasts r t (j-2) n := by
  obtain ⟨a,b⟩ := pair h
  have c : evol r t (j-2+1) = false := by rwa [show j-2+1=j-1 by omega]
  have d : evol r t (j-2+2) = true := by rwa [show j-2+2=j by omega]
  have black (k : Nat) (hk : k < n) : evol r (t+k) (j-2) = true := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases e : evol r (t+k) (j-2) with
      | true => rfl
      | false =>
        have w : Lasts r t (j-2) k := ⟨fun s hs => ih s hs (by omega),e⟩
        have v := extra_two c d w
        rw [show j-2+2=j by omega] at v
        have q := unique h v
        omega
  refine ⟨black,?_⟩
  cases e : evol r (t+n) (j-2) with
  | false => rfl
  | true =>
    have all (k : Nat) (hk : k < n+1) : evol r (t+k) (j-2) = true := by
      by_cases w : k = n
      · rwa [w]
      · exact black k (by omega)
    obtain ⟨u,v⟩ := pair_persists c d (n+1) all
    rw [show j-2+1=j-1 by omega] at u
    rw [show j-2+2=j by omega] at v
    have death := h.2
    rw [show t+(n+2)=t+(n+1)+1 by omega,evol,u,v] at death
    contradiction

/-- At time t+n the triple is 001. The next two steps first copy
the exterior bit, then complement it. -/
theorem step_back (h : Lasts r t j (n+2)) :
    evol r (t+(n+2)) (j-1) = !evol r (t+n) (j-3) := by
  have w := shorter h
  obtain ⟨a,b⟩ := pair h
  have c : evol r t (j-2+1) = false := by rwa [show j-2+1=j-1 by omega]
  have d : evol r t (j-2+2) = true := by rwa [show j-2+2=j by omega]
  obtain ⟨u,v⟩ := pair_persists c d n w.1
  rw [show j-2+1=j-1 by omega] at u
  rw [show j-2+2=j by omega] at v
  have p : evol r (t+n+1) (j-2) = evol r (t+n) (j-3) := by
    rw [evol,show j-2-1=j-3 by omega,show j-2+1=j-1 by omega,w.2,u]
    cases evol r (t+n) (j-3) <;> rfl
  have q : evol r (t+n+1) (j-1) = true := by
    rw [evol,show j-1-1=j-2 by omega,show j-1+1=j by omega,w.2,u,v]
    rfl
  rw [show t+(n+2)=t+n+1+1 by omega,evol,show j-1-1=j-2 by omega,p,q]
  cases evol r (t+n) (j-3) <;> rfl

/-- Parity of ceil(n/2). -/
def phase (n : Nat) : Bool := decide (((n+1)/2)%2 = 1)

theorem phase_step (n : Nat) : phase (n+2) = !phase n := by
  unfold phase
  by_cases p : ((n+1)/2)%2 = 1
  · simp [p,show ((n+2+1)/2)%2 ≠ 1 by omega]
  · simp [p,show ((n+2+1)/2)%2 = 1 by omega]

theorem west_at_death (h : Lasts r t j n) :
    evol r (t+n) (j-1) = xor (evol r t (j-(n : Int)-1)) (phase n) := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    match n with
    | 0 =>
      rw [show j-↑(0 : Nat)-1=j-1 by omega]
      cases evol r t (j-1) <;> rfl
    | 1 =>
      have b : evol r t j = true := h.1 0 (by omega)
      rw [evol,show j-1+1=j by omega,b,show j-↑(1 : Nat)-1=j-1-1 by omega]
      cases evol r t (j-1-1) <;> cases evol r t (j-1) <;> rfl
    | n+2 =>
      rw [step_back h,show j-3=j-2-1 by omega,ih n (by omega) (shorter h),phase_step,
          show j-2-↑n-1=j-↑(n+2)-1 by omega]
      cases evol r t (j-↑(n+2)-1) <;> cases phase n <;> rfl

theorem after_death (h : Lasts r t j n) :
    evol r (t+n+1) j =
      xor (xor (evol r t (j-(n : Int)-1)) (phase n)) (evol r (t+n) (j+1)) := by
  rw [evol,west_at_death h,h.2]
  rfl

theorem east_at_death (h : Lasts r t j n) (long : 9 ≤ n) :
    evol r (t+n) (j+1) = false ∧ evol r (t+n) (j+2) = true := by
  have last (s : Nat) (hs : s < 9) : evol r (t+(n-9)+s) j = true := by
    rw [show t+(n-9)+s=t+(n-9+s) by omega]
    exact h.1 _ (by omega)
  have q := Rule30FiniteBlackRuns.nine_black r (t+(n-9)) j last
  rwa [show t+(n-9)+9=t+n by omega] at q

theorem long_return (h : Lasts r t j n) (long : 9 ≤ n) :
    evol r (t+n+1) j = xor (evol r t (j-(n : Int)-1)) (phase n) := by
  rw [after_death h,(east_at_death h long).1]
  simp

private def eight (east : Bool) (i : Int) : Bool :=
  decide (i = -6 ∨ i = -4 ∨ i = -2 ∨ i = 0) ||
    (east && decide (i = 1 ∨ i = 3 ∨ i = 7))

private theorem lasts_eight (v : Bool) : Lasts (eight v) 0 0 8 := by
  have out : ∀ i, i ≤ -7 → eight v i = false := by
    intro i h
    simp [eight,show i ≠ -6 by omega,show i ≠ -4 by omega,show i ≠ -2 by omega,
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 7 by omega]
  have q := start_correct out 0 0
  cases v <;> exact q

/-- Eight black ticks do not suffice to ignore the east. Two finite
profiles coincide up to and including the site, have identical death
ticks, and disagree on its next colour. -/
theorem eight_not_enough :
    ∃ p q : Row, (∀ i, i ≤ 0 → p i = q i) ∧
      Lasts p 0 0 8 ∧ Lasts q 0 0 8 ∧ evol p 9 0 = false ∧ evol q 9 0 = true := by
  refine ⟨eight false,eight true,?_,lasts_eight false,lasts_eight true,?_⟩
  · intro i h
    simp [eight,show i ≠ 1 by omega,show i ≠ 3 by omega,show i ≠ 7 by omega]
  · decide

end Ruliology.CellularAutomata.Rule30After

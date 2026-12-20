module
public import Last

/-!
# A second exterior test at the last unmatched change

If the next centre is black, the second test uses the western
pair alone. If white, it uses the western second cell and a rise
of the eastern neighbour. One of the two tests must flip at every
positive multiple of the alleged period. The first test always flips.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Last
open Rule30Jen

abbrev L (t : Nat) := cell t (-2)
def rise (t : Nat) := (!E t) && E (t+1)
def second (d : Bool) (t : Nat) :=
  if d then !(L t ^^ W t) else L t ^^ rise t

private theorem table (l w c e r : Bool) :
    (if rule w c e then !(l ^^ w) else l ^^ ((!e) && rule c e r)) =
    (c ^^ rule (rule l w c) (rule w c e) (rule c e r)) := by
  cases l <;> cases w <;> cases c <;> cases e <;> cases r <;> decide

theorem outer (t : Nat) : second (C (t+1)) t = (C t ^^ C (t+2)) :=
  table (L t) (W t) (C t) (E t) (cell t 2)

/-- A single return of either one-bit reading contradicts first entry. -/
theorem twoTests {s p : Nat} (ent : Entry (s+1))
    (clk : Clock (s+1) p) {q : Nat} (hq : 0 < q) (multiple : p ∣ q) :
    signal s ≠ signal (s+q) ∧ second (C (s+1)) s ≠ second (C (s+1)) (s+q) := by
  obtain ⟨n,en⟩ := multiple
  have shift (t : Nat) (a : s < t) : C (t+q) = C t := by
    rw [en,Nat.mul_comm]
    exact periodic_mul (f := C) clk n t a
  have bad : C s ≠ C (s+q) := by
    intro same
    apply ent.2 s (by omega) q hq
    intro t l
    by_cases e : t = s
    · subst t; exact same.symm
    exact shift _ (by omega)
  have one : C (s+q+1) = C (s+1) := by
    rw [show s+q+1=s+1+q by omega,shift _ (by omega)]
  have two : C (s+q+2) = C (s+2) := by
    rw [show s+q+2=s+2+q by omega,shift _ (by omega)]
  constructor
  · rw [bit,bit,one]; exact fun e => bad (Bool.xor_left_inj.mp e)
  rw [outer,← one,outer,two]
  exact fun e => bad (Bool.xor_left_inj.mp e)

theorem blackEntry {s p : Nat} (ent : Entry (s+1))
    (clk : Clock (s+1) p) (black : C (s+1) = true)
    {q : Nat} (hq : 0 < q) (multiple : p ∣ q) :
    (L s ^^ W s) ≠ (L (s+q) ^^ W (s+q)) := by
  have h := (twoTests ent clk hq multiple).2
  rw [black] at h
  exact fun e => h (congrArg Bool.not e)

/-- If there is no unmatched event at a lag over this interval, the
two exterior signals must both change somewhere in it. No clock is assumed. -/
theorem eitherEvent {a p : Nat} (hp : 0 < p) :
    ∃ t, a ≤ t ∧ t < 2*a+3*p ∧
      (W (t+p) ≠ W t ∨ double (t+p) ≠ double t) := by
  apply Classical.byContradiction
  intro no
  have same (t : Nat) (l : a ≤ t) (r : t < 2*a+3*p) :
      W (t+p) = W t ∧ double (t+p) = double t := by
    exact ⟨Classical.byContradiction fun h => no ⟨t,l,r,.inl h⟩,
           Classical.byContradiction fun h => no ⟨t,l,r,.inr h⟩⟩
  have d (t : Nat) (l : a ≤ t) (r : t ≤ 2*a+3*p) :
      C (t+p) = C t ↔ C (a+p) = C a := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc]
      have h := same (a+n) (by omega) (by omega)
      exact ((boundary (a+n) p).mp (iff_of_true h.1 h.2)).symm.trans (ih (by omega) (by omega))
  have rep (t : Nat) (l : a ≤ t) (r : t ≤ 2*a+2*p) : C (t+2*p) = C t := by
    have u := (d (t+p) (by omega) (by omega)).trans (d t l (by omega)).symm
    rw [show t+2*p=t+p+p by omega]
    have tr (x y z : Bool) (h : x = y ↔ y = z) : x = z := by
      cases x <;> cases y <;> cases z <;> simp_all
    exact tr _ _ _ u
  apply Rule30MaskedJen.window_jen (show a < a+2*p by omega)
  · intro j r
    rw [show a+2*p+j=a+j+2*p by omega]
    exact (rep _ (by omega) (by omega)).symm
  · intro j r
    have one := rep (a+j+1) (by omega) (by omega)
    rw [show a+j+1+2*p=a+2*p+j+1 by omega] at one
    change (W (a+2*p+j) ^^ Rule30MaskedJen.orCol 0 (a+2*p+j)) =
      (W (a+j) ^^ Rule30MaskedJen.orCol 0 (a+j)) at one
    have w : W (a+2*p+j) = W (a+j) := by
      rw [show a+2*p+j=a+j+p+p by omega,
        (same _ (by omega) (by omega)).1,(same _ (by omega) (by omega)).1]
    rw [w] at one
    exact (Bool.xor_right_inj.mp one).symm

end Ruliology.CellularAutomata.Rule30Last

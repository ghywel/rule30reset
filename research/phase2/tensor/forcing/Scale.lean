module
public import Branches
public import Ruliology.CellularAutomata.Rule30BlackRunErosion

/-!
# Seed guarantees for two return tests

Mixed centre blocks and a finite deadline for two odd counts.
The multiplicative order statements are separate hand arguments.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Scale

theorem mixed (a : Nat) (ha : 5 ≤ a) :
    (∃ t, a ≤ t ∧ t < 2*a ∧ C t = true) ∧ (∃ t, a ≤ t ∧ t < 2*a ∧ C t = false) := by
  refine ⟨Rule30CenterRuns.exists_black' a (by omega), ?_⟩
  by_cases h : a = 5
  · subst a
    exact ⟨6,by decide,by decide,by decide⟩
  apply Classical.byContradiction
  intro bad
  have run (i : Nat) (hi : i < a) : Rule30Prize.center (a+i) = true := by
    have e : C (a+i) ≠ false := fun g => bad ⟨a+i,by omega,by omega,g⟩
    change C (a+i) = true
    cases hx : C (a+i) with
    | true => rfl
    | false => exact False.elim (e hx)
  have := Rule30BlackRunErosion.black_run_le_erosion a a (by omega) run
  omega

def parity (x : Nat → Bool) (h : Nat) (a : Nat) : Nat → Bool
  | 0 => false
  | n+1 => x a ^^ parity x h (a+h) n

theorem slide (x : Nat → Bool) (h a n : Nat) :
    (parity x h a n ^^ parity x h (a+h) n) = (x a ^^ x (a+n*h)) := by
  induction n generalizing a with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,parity,Bool.xor_assoc,← Bool.xor_assoc (parity _ _ _ n),Bool.xor_comm (parity _ _ _ n)]
    rw [Bool.xor_assoc (x (a+h)),ih (a+h),Nat.succ_mul,show a+(n*h+h)=a+h+n*h by omega]
    simp

abbrev nextC (a : Nat) := C (a+1)

theorem relation (h a n : Nat) :
    parity nextC h a n = (parity W h a n ^^ parity Y h a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,parity,ih,show nextC a = (W a ^^ Y a) from rfl]
    generalize W a = b
    generalize Y a = c
    generalize parity W h (a+h) n = d
    generalize parity Y h (a+h) n = e
    cases b <;> cases c <;> cases d <;> cases e <;> decide

def Two (c w y : Bool) : Prop :=
  (c = true ∧ w = true ∧ y = false) ∨ (c = true ∧ w = false ∧ y = true) ∨
  (c = false ∧ w = true ∧ y = true)

private theorem quiet {c w y : Bool} (e : c = (w ^^ y)) (b : ¬Two c w y) :
    c = false ∧ y = false := by
  cases c <;> cases w <;> cases y <;> simp_all [Two]

theorem deadline (S h n : Nat) (hn : 0 < n) (hh : 0 < h) :
    ∃ a, S ≤ a ∧ a ≤ 2*S+n*h+h+1 ∧
      Two (parity nextC h a n) (parity W h a n) (parity Y h a n) := by
  apply Classical.byContradiction
  intro bad
  have q (a) (l : S ≤ a) (r : a ≤ 2*S+n*h+h+1) :=
    quiet (relation h a n) (fun e => bad ⟨a,l,r,e⟩)
  have pos := Nat.mul_pos hn hh
  apply Rule30MaskedJen.window_jen (show S+1 < S+1+n*h by omega)
  · intro i hi
    have e := slide nextC h (S+i) n
    rw [(q (S+i) (by omega) (by omega)).1,(q (S+i+h) (by omega) (by omega)).1] at e
    unfold nextC at e
    rw [show S+i+1=S+1+i by omega,show S+i+n*h+1=S+1+n*h+i by omega] at e
    simpa [C] using e.symm
  · intro i hi
    have e := slide Y h (S+1+i) n
    rw [(q (S+1+i) (by omega) (by omega)).2,(q (S+1+i+h) (by omega) (by omega)).2] at e
    rw [show S+1+i+n*h=S+1+n*h+i by omega] at e
    simpa [Y] using e.symm

end Ruliology.CellularAutomata.Rule30Branches.Scale

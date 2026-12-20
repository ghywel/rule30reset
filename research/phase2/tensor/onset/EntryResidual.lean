module
public import EntryStreams

/-!
# Testing a proposed centre word with the exterior channels

Select the channel by the proposed bit two steps later. For targets
with no consecutive blacks, passing this exterior test from T onwards
is equivalent to exact agreement from T onwards. For arbitrary targets,
a false positive requires two proposed black dates ending at every
sufficiently late fall of the eastern neighbour.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EntryResidual
open Rule30Jen Rule30EntryStreams

def miss (a : Nat → Bool) (t : Nat) := cell t 0 ^^ a t

def residual (a : Nat → Bool) (t : Nat) :=
  channel (a (t+2)) t ^^ a t ^^ a (t+1)

def Pass (a : Nat → Bool) (t : Nat) :=
  channel (a (t+2)) t = (a t ^^ a (t+1))

private theorem linear (b c : Bool) (t : Nat) :
    channel b t = (channel c t ^^ (cell t 1 && (c ^^ b))) := by
  unfold channel reading
  cases cell t 1 <;> cases b <;> cases c <;> simp

/-- A wrong target affects the current test through three dates only.
The coefficient of the third error is the actual eastern bit. -/
theorem identity (a : Nat → Bool) (t : Nat) :
    residual a t = (miss a t ^^ miss a (t+1) ^^ (cell t 1 && miss a (t+2))) := by
  have h : channel (cell (t+2) 0) t = (cell t 0 ^^ cell (t+1) 0) := selected (cell t)
  unfold residual miss
  rw [linear (a (t+2)) (cell (t+2) 0),h]
  generalize (cell t 1 && (cell (t+2) 0 ^^ a (t+2))) = z
  cases cell t 0 <;> cases cell (t+1) 0 <;> cases a t <;> cases a (t+1) <;> cases z <;> rfl

theorem pass_iff (a : Nat → Bool) (t : Nat) :
    Pass a t ↔ miss a t = (miss a (t+1) ^^ (cell t 1 && miss a (t+2))) := by
  have test : Pass a t ↔ residual a t = false := by
    unfold Pass residual
    generalize channel (a (t+2)) t = b
    generalize a t = c
    generalize a (t+1) = d
    cases b <;> cases c <;> cases d <;> decide
  rw [test,identity]
  generalize miss a t = b
  generalize miss a (t+1) = c
  generalize (cell t 1 && miss a (t+2)) = d
  cases b <;> cases c <;> cases d <;> decide

private theorem noMiss {a : Nat → Bool} {t : Nat} :
    miss a t = false ↔ cell t 0 = a t := by
  unfold miss
  cases cell t 0 <;> cases a t <;> decide

/-- Any two correct successive centre readings close a passing interval
backwards. -/
theorem close {a : Nat → Bool} {s j : Nat} (le : s ≤ j)
    (test : ∀ i, s ≤ i → i < j → Pass a i)
    (first : cell j 0 = a j) (second : cell (j+1) 0 = a (j+1)) :
    cell s 0 = a s := by
  suffices ∀ n t, t+n=j → s ≤ t → miss a t = false ∧ miss a (t+1) = false from
    noMiss.mp (this (j-s) s (by omega) (by omega)).1
  intro n
  induction n with
  | zero =>
    intro t eq _
    have h : t=j := by omega
    subst t
    exact ⟨noMiss.mpr first,noMiss.mpr second⟩
  | succ n ih =>
    intro t eq ht
    obtain ⟨h,k⟩ := ih (t+1) (by omega) (by omega)
    refine ⟨?_,h⟩
    rw [(pass_iff a t).mp (test _ ht (by omega)),h,k]
    simp

private theorem eastFall (t : Nat) (h : cell t 1 = true) :
    cell (t+1) 1 = (!cell t 0) := by
  change rule (cell t 0) (cell t 1) (cell t 2) = _
  rw [h]
  cases cell t 0 <;> rfl

/-- At a false positive, every later fall at +1 must end a black pair
in the target. Only the finite test through the tick after the fall is used. -/
theorem obstruction {a : Nat → Bool} {s j : Nat} (le : s ≤ j)
    (test : ∀ i, s ≤ i → i ≤ j+2 → Pass a i)
    (wrong : cell s 0 ≠ a s)
    (black : cell (j+1) 1 = true) (white : cell (j+2) 1 = false) :
    a j = true ∧ a (j+1) = true ∧ cell j 1 = true ∧
      cell j 0 = false ∧ cell (j+1) 0 = true := by
  have h (i : Nat) (lo : s ≤ i) (hi : i ≤ j+2) := (pass_iff a i).mp (test i lo hi)
  have q := h (j+2) (by omega) (by omega)
  rw [white] at q
  simp at q
  have r : miss a (j+2) = true := by
    cases z : miss a (j+2)
    · exact False.elim (wrong (close (j := j+2) (by omega)
        (fun i lo hi => test i lo (by omega)) (noMiss.mp z) (noMiss.mp (q.symm.trans z))))
    rfl
  have u := h (j+1) (by omega) (by omega)
  rw [black,← q,r] at u
  have v := h j le (by omega)
  rw [u,r] at v
  simp at u v
  have e : cell j 1 = true := by
    cases z : cell j 1
    · exact False.elim (wrong (close le (fun i lo hi => test i lo (by omega))
        (noMiss.mp (v.trans z)) (noMiss.mp u)))
    rfl
  have b := eastFall j e
  have c := eastFall (j+1) black
  rw [black] at b
  rw [white] at c
  have C0 : cell j 0 = false := by cases k : cell j 0 <;> simp [k] at b ⊢
  have C1 : cell (j+1) 0 = true := by cases k : cell (j+1) 0 <;> simp [k] at c ⊢
  have A0 : a j = true := by
    unfold miss at v
    simpa [C0] using v.trans e
  exact ⟨A0,(noMiss.mp u).symm.trans C1,e,C0,C1⟩

theorem falls (s : Nat) :
    ∃ j ≥ s, cell (j+1) 1 = true ∧ cell (j+2) 1 = false := by
  apply Classical.byContradiction
  intro no
  apply Rule30Prize.no_column_eventually_constant 1
  apply Rule30Prize.eventually_const_of_mono (T := s+1)
  intro t ht b
  cases t with
  | zero => omega
  | succ j =>
    cases h : cell (j+2) 1
    · exact False.elim (no ⟨j,by omega,b,h⟩)
    rfl

/-- Targets with no adjacent black dates may be arbitrary, periodic
or otherwise. Agreement and the exterior test have the same onset. -/
theorem isolated {a : Nat → Bool} {T : Nat}
    (sep : ∀ i ≥ T, a i = true → a (i+1) = false) :
    (∀ i ≥ T, Pass a i) ↔ (∀ i ≥ T, cell i 0 = a i) := by
  constructor
  · intro test s hs
    apply Classical.byContradiction
    intro wrong
    obtain ⟨j,le,b,w⟩ := falls s
    obtain ⟨g,k,_⟩ := obstruction le (fun i lo _ => test i (by omega)) wrong b w
    exact Bool.noConfusion (k.symm.trans (sep j (by omega) g))
  · intro agree i hi
    rw [pass_iff,noMiss.mpr (agree i hi),noMiss.mpr (agree (i+1) (by omega)),
      noMiss.mpr (agree (i+2) (by omega))]
    simp

end Ruliology.CellularAutomata.Rule30EntryResidual

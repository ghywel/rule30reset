module
public import Trail

/-! The moving endpoint of the known prefix. The initial width can come
    from an overestimate of a recurrent entrance, as in R435. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30RootedWhiteReturns (Column)
open Rule30RecurrentStrip (Reset)
set_option autoImplicit false
variable {x d : Nat → Column} {w t s a b i j k n T : Nat}

/-- Start with positions [0,w]. Extend by one precisely on a black right edge. -/
def width (x : Nat → Column) (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => let m := width x w t; if x m t then m+1 else m

theorem width_step : width x w t ≤ width x w (t+1) ∧ width x w (t+1) ≤ width x w t+1 := by
  simp only [width]
  split <;> omega

theorem width_mono (h : t ≤ s) : width x w t ≤ width x w s := by
  induction s with
  | zero => rw [show t=0 by omega]; omega
  | succ s ih =>
    by_cases e : t=s+1
    · rw [e]; omega
    exact Nat.le_trans (ih (by omega)) width_step.1

theorem width_limit : width x w t ≤ w+t := by
  induction t with
  | zero => simp [width]
  | succ t ih => have := (width_step (x:=x) (w:=w) (t:=t)).2; omega

/-- Starting with the driver alone, the forward and backward scans describe
    the very same set of accessible sites. -/
theorem visits_iff (pos : 0 < k) : Visits x k t ↔ k ≤ width x 1 t := by
  constructor
  · intro v
    induction v with
    | start t => exact width_mono (t:=0) (Nat.zero_le t)
    | @move j u t _ blk lt ih =>
      apply Nat.le_trans _ (width_mono (t:=u+1) lt)
      by_cases same : j=width x 1 u
      · rw [width,←same,blk]; simp
      have := (width_step (x:=x) (w:=1) (t:=u)).1
      omega
  · induction t generalizing k with
    | zero =>
      intro hi
      rw [width] at hi
      rw [show k=1 by omega]
      exact .start _
    | succ t ih =>
      intro hi
      by_cases early : k ≤ width x 1 t
      · cases ih pos early with
        | start => exact .start _
        | move path black before => exact .move path black (by omega)
      rw [width] at hi
      split at hi
      · rename_i blk
        rw [show k=width x 1 t+1 by omega]
        have base : width x 1 0 ≤ width x 1 t := width_mono (Nat.zero_le t)
        rw [width] at base
        exact .move (ih base (Nat.le_refl _)) blk (by omega)
      · omega

/-- Starting with a known prefix, the forward scan can neither pass an
    unseen permanent white nor report a wrong bit, even when it grows past
    the known lower bound on the gap. -/
theorem width_sound (hd : Recurrence d) (wa : White d a) (wb : White d b)
    (fit : a+w ≤ b) (px : Patch x (w+T) T)
    (same : ∀ i, i ≤ w → x i 0 = d (a+i) s)
    (input : ∀ r, r ≤ T → x 1 r = d (a+1) (s+r)) (ht : t ≤ T) :
    a+width x w t ≤ b ∧ ∀ i, i ≤ width x w t → x i t = d (a+i) (s+t) := by
  induction t with
  | zero => exact ⟨fit,same⟩
  | succ t ih =>
    obtain ⟨prev,eq⟩ := ih (by omega)
    have bd := (width_step (x:=x) (w:=w) (t:=t)).2
    have extra (e : width x w t < width x w (t+1)) : x (width x w t) t = true := by
      rw [width] at e
      split at e
      · assumption
      · omega
    constructor
    · by_cases h : a+width x w t=b
      · by_cases grew : width x w t < width x w (t+1)
        · have bad := extra grew
          rw [eq _ (Nat.le_refl _),h,wb] at bad
          contradiction
        omega
      omega
    intro i le
    match i with
    | 0 => exact (px.base _ ht).trans (wa _).symm
    | 1 => exact input _ ht
    | j+2 =>
      have cap := width_limit (x:=x) (w:=w) (t:=t+1)
      have p := px.step j (by omega) t ht
      have q := (part_ok (s:=s) (w:=w+T) (T:=T) hd wa).step j (by omega) t ht
      unfold part at q
      rw [p,q,eq j (by omega),←eq (j+1) (by omega)]
      by_cases old : j+2 ≤ width x w t
      · rw [eq (j+2) old]
      · have blk := extra (by omega)
        rw [show width x w t=j+1 by omega] at blk
        simp [blk]

theorem width_capture (hd : Recurrence d) (wa : White d a) (wb : White d b)
    (fit : a+w ≤ b) (px : Patch x (w+T) T)
    (same : ∀ i, i ≤ w → x i 0 = d (a+i) s)
    (input : ∀ r, r ≤ T → x 1 r = d (a+1) (s+r))
    (room : j+1+n ≤ width x w T) (word : Reset (fun i => x i T) j n) :
    Catch d a b (s+T) := by
  obtain ⟨bound,eq⟩ := width_sound hd wa wb fit px same input (Nat.le_refl _)
  refine ⟨a+j,n,by omega,by omega,word.1,(eq j (by omega)).symm.trans word.2.1,?_,?_⟩
  · intro i hi
    simpa only [Nat.add_assoc] using (eq (j+1+i) (by omega)).symm.trans (word.2.2.1 i hi)
  · simpa only [Nat.add_assoc] using (eq (j+1+n) room).symm.trans word.2.2.2

end Ruliology.CellularAutomata.Rule30WhiteMasks

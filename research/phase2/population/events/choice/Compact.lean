module
public import West
public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Infinite and finite western criteria

Reuse Rule30BinaryLimits.limit_prefix and Rule30LightCone.evol_window.
A western launch fixes the entire nonpositive half of the row. A limit
of longer and longer eastern completions is therefore a genuine completion.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.West
open Rule30Realization Rule30BinaryLimits Rule30LightCone

/-- One right half meets every deadline for this same western launch. -/
def Completes (l : Nat → Bool) (c : Bool) : Prop :=
  ∃ x : History, Law x ∧ left x 0 = l ∧ x 0 0 = c ∧ ∀ n, Quiet x 0 n

private theorem restart_zero {x : History} (law : Law x) (t : Nat) (p : Int) :
    evol (x 0) t p = x t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [evol, law, ih, ih, ih]

/-- A single infinite quiet completion exists exactly when the west
cannot force an interruption at any prescribed finite horizon. -/
theorem completes_iff (l : Nat → Bool) (c : Bool) :
    Completes l c ↔ ∀ n, ¬ Forces l c n := by
  constructor
  · rintro ⟨x,law,west,centre,q⟩ n h
    exact h x law west centre (q n)
  intro h
  have existsAt (n : Nat) : ∃ x : History, Law x ∧ left x 0 = l ∧ x 0 0 = c ∧ Quiet x 0 n := by
    apply Classical.byContradiction
    intro no
    exact h n (fun x law hl hc q => no ⟨x,law,hl,hc,q⟩)
  let x := fun n => (existsAt n).choose
  have good (n : Nat) : Law (x n) ∧ left (x n) 0 = l ∧ x n 0 0 = c ∧ Quiet (x n) 0 n :=
    (existsAt n).choose_spec
  obtain ⟨e,he⟩ := limit_prefix (fun i j => x i 0 (1 + (j:Int)))
  let r : Int → Bool := fun p => if p ≤ 0 then x 0 0 p else e (p-1).toNat
  have hl : left (evol r) 0 = l := by
    funext i
    show r (-1 - (i:Int)) = l i
    rw [show r (-1 - (i:Int)) = x 0 0 (-1 - (i:Int)) from ite_eq_left (by omega)]
    exact congrFun (good 0).2.1 i
  have hc : evol r 0 0 = c := (good 0).2.2.1
  refine ⟨evol r,law_evol _,hl,hc,?_⟩
  intro n
  obtain ⟨i,hi,agree⟩ := he n n
  have same (p : Int) (hp : p ≤ (n:Int)) : r p = x i 0 p := by
    by_cases w : p ≤ 0
    · simp only [r,w,↓reduceIte]
      by_cases z : p = 0
      · subst p; exact (good 0).2.2.1.trans (good i).2.2.1.symm
      have t := congrFun ((good 0).2.1.trans (good i).2.1.symm) (-1-p).toNat
      unfold left at t
      rwa [show -1 - ((-1-p).toNat:Int) = p by omega] at t
    · simp only [r,w,↓reduceIte]
      have t := agree (p-1).toNat (by omega)
      rw [show 1 + ((p-1).toNat:Int) = p by omega] at t
      exact t.symm
  have sameC (k : Nat) (hk : k ≤ n) : evol r k 0 = x i k 0 := by
    rw [←restart_zero (good i).1 k 0]
    exact evol_window (fun p _ hp => same p (by omega))
  intro k hk
  rw [sameC _ (by omega),sameC _ (by omega)]
  exact (good i).2.2.2 k (by omega)

/-- Every finite shadow prefix passes iff one east works forever. -/
theorem completes_iff_check (l : Nat → Bool) (c : Bool) :
    Completes l c ↔ ∀ n, check (swin l c 0 n) = false := by
  simp only [completes_iff, forces_iff_check, Bool.not_eq_true]

/-- Factor version. All lengths and all starting dates are allowed. -/
theorem completes_iff_factors (l : Nat → Bool) (c : Bool) :
    Completes l c ↔ ∀ m w, SReads l c m w → ¬ Forbidden w := by
  constructor
  · rintro ⟨x,law,hl,hc,q⟩ m w r f
    rw [←hl,←hc] at r
    exact certificate law f r (q _)
  intro h
  rw [completes_iff_check]
  intro n
  exact Bool.eq_false_iff.mpr (fun z =>
    h 0 _ (sreads_swin l c n 0) (forbidden_of_check z))

theorem QWu_of_QW (h : QW) : QWu := by
  intro l c hl
  apply Classical.byContradiction
  intro no
  obtain ⟨x,law,hx,_,q⟩ := (completes_iff l c).mpr (fun n g => no ⟨n,g⟩)
  obtain ⟨N,white⟩ := hl
  have e : LeftFinite (x 0) := by
    refine ⟨-(N:Int),fun j hj => ?_⟩
    have t := congrFun hx (-1-j).toNat
    unfold left at t
    rw [show -1 - ((-1-j).toNat:Int) = j by omega,white _ (by omega)] at t
    exact t
  obtain ⟨t,a,b⟩ := h x law e
  exact q (t+1) t (by omega) (by simpa using And.intro a b)

theorem QW_iff_QWu : QW ↔ QWu := ⟨QWu_of_QW, QW_of_QWu⟩

theorem QW_iff_check : QW ↔ ∀ l c, FiniteLeft l → ∃ n, check (swin l c 0 n) = true :=
  QW_iff_QWu.trans QWu_iff_check

theorem QW_iff_factors :
    QW ↔ ∀ l c, FiniteLeft l → ∃ m w, Forbidden w ∧ SReads l c m w := by
  refine ⟨?_,QW_of_shadow⟩
  intro h l c hl
  obtain ⟨n,a⟩ := QW_iff_check.mp h l c hl
  exact ⟨0,_,forbidden_of_check a,sreads_swin l c n 0⟩

end Ruliology.CellularAutomata.Rule30EventWords.West

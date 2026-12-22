module
public import Compact

/-!
# One finite interruption deadline per western width
All cells strictly west of position -w start white. The centre and
the eastern half remain arbitrary.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.West
open Rule30Jen Rule30Realization Rule30LightCone

theorem Forces.mono {l : Nat → Bool} {c : Bool} {n m : Nat}
    (f : Forces l c n) (le : n ≤ m) : Forces l c m :=
  fun x law hl hc q => f x law hl hc (fun k hk => q k (by omega))

def pad (row : List Bool) (i : Nat) : Bool := row.getD i false

private theorem pad_off (row : List Bool) (i : Nat) (le : row.length ≤ i) :
    pad row i = false := by
  simp [pad,List.getD_eq_getElem?_getD,List.getElem?_eq_none le]

private theorem pad_read {l : Nat → Bool} {w : Nat}
    (off : ∀ i, w ≤ i → l i = false) : pad ((List.range w).map l) = l := by
  funext i
  by_cases h : i < w
  · simp [pad,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
  · rw [pad_off _ _ (by simp; omega),off _ (by omega)]

/-- A finite test of a proposed common deadline. The west is read
outwards from position -1 and padded with white. -/
def widthCheck (w n : Nat) : Bool :=
  (allLists w).all fun row =>
    check (swin (pad row) false 0 n) && check (swin (pad row) true 0 n)

theorem widthCheck_iff (w n : Nat) :
    widthCheck w n = true ↔ ∀ l c, (∀ i, w ≤ i → l i = false) → Forces l c n := by
  simp only [widthCheck, List.all_eq_true, Bool.and_eq_true, ←forces_iff_check]
  constructor
  · intro h l c off
    have mem := mem_allLists ((List.range w).map l)
    rw [List.length_map,List.length_range] at mem
    have e := h _ mem
    rw [pad_read off] at e
    cases c
    · exact e.1
    · exact e.2
  intro h row mem
  have off : ∀ i, w ≤ i → pad row i = false := by
    rw [←length_of_mem_allLists _ _ mem]
    exact pad_off row
  exact ⟨h _ _ off,h _ _ off⟩

private theorem common (h : QWu) (rows : List (List Bool)) :
    ∃ n, ∀ row ∈ rows, ∀ c, Forces (pad row) c n := by
  induction rows with
  | nil => exact ⟨0,by simp⟩
  | cons row rows ih =>
    have fin : FiniteLeft (pad row) := ⟨row.length,pad_off row⟩
    obtain ⟨t,a⟩ := h _ false fin
    obtain ⟨u,b⟩ := h _ true fin
    obtain ⟨v,d⟩ := ih
    refine ⟨max (max t u) v,?_⟩
    intro r mem c
    rcases List.mem_cons.mp mem with same | rest
    · subst r
      cases c
      · exact a.mono (by omega)
      · exact b.mono (by omega)
    exact (d _ rest c).mono (by omega)

/-- A uniform horizon over all launches of each fixed width is
equivalent to the pointwise statement with arbitrary east. -/
theorem QW_iff_width : QW ↔ ∀ w, ∃ n, widthCheck w n = true := by
  rw [QW_iff_QWu]
  constructor
  · intro h w
    obtain ⟨n,g⟩ := common h (allLists w)
    refine ⟨n,(widthCheck_iff _ _).mpr ?_⟩
    intro l c off
    have mem := mem_allLists ((List.range w).map l)
    rw [List.length_map,List.length_range] at mem
    rw [←pad_read off]
    exact g _ mem _
  rintro h l c ⟨w,off⟩
  obtain ⟨n,g⟩ := h w
  exact ⟨n,(widthCheck_iff _ _).mp g _ _ off⟩

private def stripe (p : Int) : Bool := decide (p%2 = 0)

private theorem stripe_still (t : Nat) (p : Int) : evol stripe t p = stripe p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [evol,ih,ih,ih]
    by_cases h : p%2 = 0
    · simp [stripe,rule,h,show (p-1)%2 ≠ 0 by omega]
    · simp [stripe,rule,h,show (p-1)%2 = 0 by omega,show (p+1)%2 = 0 by omega]

/-- Clipping the stationary alternating row west of -w leaves the
centre black through time w. Counting pairs by their second tick,
any common deadline must therefore be at least w+2. -/
theorem widthCheck_lower {w n : Nat} (h : widthCheck w n = true) : w + 2 ≤ n := by
  let r : Int → Bool := fun p => if p < -(w:Int) then false else stripe p
  have off : ∀ i, w ≤ i → left (evol r) 0 i = false := by
    intro i le
    show r (-1-(i:Int)) = false
    exact ite_eq_left (by omega)
  have black (k : Nat) (le : k ≤ w) : evol r k 0 = true := by
    have same : evol r k 0 = evol stripe k 0 :=
      evol_window (fun p hp _ => ite_eq_right (by omega))
    rw [same,stripe_still]
    rfl
  apply Classical.byContradiction
  intro small
  apply (widthCheck_iff _ _).mp h _ _ off _ (law_evol r) rfl rfl
  intro k hk white
  exact Bool.noConfusion ((black _ (by omega)).symm.trans white.1)

end Ruliology.CellularAutomata.Rule30EventWords.West

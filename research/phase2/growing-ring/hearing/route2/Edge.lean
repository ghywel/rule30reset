module

public import Fast
public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30CanonicalFactors

/-! Looking back across a cut of phase 14. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Realization

/-- First disagreement at `r`, precisely where the reference phase is 14. -/
def Edge (y : Int → Bool) (r : Int) :=
  (∀ i, i < r → y i = Q (14+r-i)) ∧ y r = false

/-- Read the parent at r-k by working from the two free bits at r, r+1. -/
private def scan (b u v : Bool) : Nat → Bool
  | 0 => u
  | 1 => rule b u v
  | k+2 => rule (Q (15+(k:Int))) (scan b u v (k+1)) (scan b u v k)

private theorem undo (b u v : Bool) : rule (rule b u v) u v = b := by
  cases b <;> cases u <;> cases v <;> decide

/-- Seven correct cells immediately west of the cut force two correct
    parent cells, and an error at the cut forces the same error six places back. -/
theorem retreat {x y : Int → Bool} {r : Int}
    (h : ∀ i, y i = rule (x (i-1)) (x i) (x (i+1)))
    (a : ∀ i, i < r → y i = Q (14+r-i)) :
    (∀ i, i < r-6 → x i = Q (14+(r-6)-i)) ∧ (y r = false → x (r-6) = false) := by
  have back (i) : x (i-1) = rule (y i) (x i) (x (i+1)) := by rw [h,undo]
  let f := scan (y r) (x r) (x (r+1))
  have read (k : Nat) : x (r-k) = f k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp [f,scan]
      | 1 => exact back r
      | k+2 =>
        rw [show r-((k+2:Nat):Int)=r-((k+1:Nat):Int)-1 by omega,back,a _ (by omega),
          show r-((k+1:Nat):Int)+1=r-k by omega,ih (k+1) (by omega),ih k (by omega),
          show 14+r-(r-((k+1:Nat):Int)) = 15+k by omega]
        rfl
  have check : ∀ b u v, scan b u v 7 = Q 15 ∧ scan b u v 8 = Q 16 ∧
      (b = false → scan b u v 6 = false) := by decide +kernel
  obtain ⟨s,t,u⟩ := check (y r) (x r) (x (r+1))
  have ok (n : Nat) : ∀ i, r-8-n ≤ i → i < r-6 → x i = Q (14+(r-6)-i) := by
    induction n with
    | zero =>
      intro i l g
      rcases (show i = r-7 ∨ i = r-8 by omega) with e|e
      · rw [e,show 14+(r-6)-(r-7)=15 by omega]
        exact (read 7).trans s
      · rw [e,show 14+(r-6)-(r-8)=16 by omega]
        exact (read 8).trans t
    | succ n ih =>
      intro i l g
      by_cases w : r-8-n ≤ i
      · exact ih i w g
      have eq := back (i+1)
      rw [show i+1-1=i by omega,a _ (by omega),ih (i+1) (by omega) (by omega),
        ih (i+1+1) (by omega) (by omega)] at eq
      have tileEq := tile_ok (14+(r-6)) 0 (i+1)
      rw [show i+1-1=i by omega] at tileEq
      simp only [tile, Int.natCast_zero, Int.mul_zero, Int.add_zero] at tileEq
      rw [phase (i := 14+(r-6)-(i+1)+6*((0+1:Nat):Int)) (j := 14+r-(i+1)) (by omega)] at tileEq
      rw [eq,tileEq,undo]
  exact ⟨fun i hi => ok (r-i).toNat i (by omega) hi,fun h0 => (read 6).trans (u h0)⟩

private theorem finite_edges (n : Nat) (r : Int) :
    ∃ y, ∀ t : Nat, t ≤ n → Edge (evol y t) (r+6*t) := by
  induction n generalizing r with
  | zero =>
    refine ⟨fun i => if i < r then Q (14+r-i) else false,?_⟩
    intro t h
    obtain rfl : t = 0 := by omega
    simp [Edge,evol]; intros; assumption
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (r+6)
    obtain ⟨x,he⟩ := Rule30CanonicalFactors.evol_one_step_fiber_sizes.1 y
    have eq (t : Nat) : evol x (t+1) = evol y t := by
      induction t with
      | zero => exact he
      | succ t ih =>
        funext i
        rw [evol,ih,evol]
    refine ⟨x,?_⟩
    intro t ht
    cases t with
    | zero =>
      have a := hy 0 (by omega)
      rw [← eq] at a
      have v := retreat (x := evol x 0) (y := evol x 1) (fun _ => rfl) a.1
      rw [show r+6*((0:Nat):Int)=r+6+6*((0:Nat):Int)-6 by omega]
      exact ⟨v.1,v.2 a.2⟩
    | succ t =>
      rw [eq,show r+6*((t+1:Nat):Int) = r+6+6*t by omega]
      exact hy t (by omega)

private theorem local_evol {x y : Int → Bool} {b : Int} (h : ∀ i, i ≤ b → x i = y i)
    (t : Nat) (i : Int) (hi : i+t ≤ b) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [evol,evol,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

/-- There is one infinite trajectory with its first discrepancy exactly six
    places farther east at every tick. No time-dependent choice of row. -/
theorem exact_edge : ∃ x : Space, Full x ∧
    (∀ t : Nat, x t (-14-t) = true) ∧ Through x 14 (-1) 0 ∧
    ∀ t : Nat, (∀ i : Int, i < 6*t → x t i = tile 14 t i) ∧ x t (6*(t:Int)) ≠ tile 14 t (6*(t:Int)) := by
  let f := fun n => (finite_edges n 0).choose
  have g := fun n => (finite_edges n 0).choose_spec
  obtain ⟨u,hu⟩ := Rule30BinaryLimits.limit_prefix (fun n j => f n j)
  let y := fun i : Int => if i < 0 then Q (14-i) else u i.toNat
  have edge (t : Nat) : Edge (evol y t) (6*t) := by
    obtain ⟨n,hn,he⟩ := hu (7*t+1) t
    have same (i : Int) (hi : i ≤ 7*t) : y i = f n i := by
      unfold y
      split
      · have v : f n i = Q (14+ (0+6*((0:Nat):Int))-i) := (g n 0 (by omega)).1 i (by omega)
        exact (phase (by omega)).trans v.symm
      · have v := he i.toNat (by omega)
        rw [show (i.toNat:Int) = i by omega] at v
        exact v.symm
    have v : Edge (evol (f n) t) (6*t) := by simpa [f] using g n t hn
    exact ⟨fun i h => (local_evol same t i (by omega)).trans (v.1 i h),
      (local_evol same t _ (by omega)).trans v.2⟩
  have less (t : Nat) (i : Int) (hi : i < 6*t) : evol y t i = tile 14 t i :=
    ((edge t).1 _ hi).trans (phase (by omega))
  refine ⟨evol y,fun _ _ => rfl,?_,fun i h t _ => less t i (by omega),fun t => ⟨less t,?_⟩⟩
  · intro t
    rw [less _ _ (by omega)]
    exact (phase (j := 14-(14-(t:Int))+6*t) (by omega)).trans (tile_black 14 t)
  · rw [(edge t).2, show tile 14 t (6*t) = Q 14 from phase (by omega)]
    decide +kernel


/-- A discrepancy cannot disappear everywhere. At least one disagreement
    stays within 27 cells of the predicted upper line or farther west. -/
theorem persists {x : Space} (hx : Full x) {z d : Int} {S : Nat}
    (bad : x S d ≠ tile z S d) (n : Nat) :
    ∃ i, i ≤ d+27+6*n ∧ x (S+n) i ≠ tile z (S+n) i := by
  let r := d+1+((z+6*S-d-15)%28)
  have eq (t : Nat) (i : Int) : tile z (S+t) i = Q (14+(r+6*t)-i) :=
    phase (by unfold r; omega)
  have step (t : Nat) (a : ∀ i, i < r+6*t → x (S+t) i = Q (14+(r+6*t)-i)) : False := by
    induction t with
    | zero => exact bad ((a d (by unfold r; omega)).trans (eq 0 d).symm)
    | succ t ih =>
      have b := (retreat (x := x (S+t)) (y := x (S+(t+1))) (hx (S+t)) a).1
      rw [show r+6*((t+1:Nat):Int)-6=r+6*t by omega] at b
      exact ih b
  apply Classical.byContradiction
  intro h
  apply step n
  intro i hi
  have ok : x (S+n) i = tile z (S+n) i :=
    Classical.byContradiction (fun ne => h ⟨i,by unfold r at hi; omega,ne⟩)
  exact ok.trans (eq n i)

/-- Every incomplete copy in the full-line theorem has asymptotic speed
    exactly six. The constants do not depend on the elapsed time. -/
theorem bounded_front {x : Space} (hx : Full x) {z c d : Int} {S : Nat}
    (u : Through x z c S) (bad : x S d ≠ tile z S d) (n : Nat) :
    (∀ i, i ≤ c-9+6*n → x (S+n) i = tile z (S+n) i) ∧
    ∃ i, c-9+6*n < i ∧ i ≤ d+27+6*n ∧ x (S+n) i ≠ tile z (S+n) i := by
  have a := fun i hi => expanding hx u n i hi (S+n) (Nat.le_refl _)
  obtain ⟨i,le,ne⟩ := persists hx bad n
  exact ⟨a,i,Int.lt_of_not_ge (fun h => ne (a i h)),le,ne⟩

end Ruliology.CellularAutomata.Rule30ShortPair

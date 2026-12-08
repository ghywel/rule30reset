import TracePairs

/-! The black cell opening the two-bit corner and the white gates that
carry its signal have distinct leftmost ancestors. Their joint weight is
one assignment of L fair pivot bits, with every other bit fixed. -/
namespace CornerGates
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window)
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (evol_restart)
open TracePairs (Row Read cell)

def read (L i : Nat) : Read := if i=0 then cell ((L:Int)-2) 0 else cell ((L:Int)-1-i) i

def Event (L : Nat) (x : Row) := x ((L:Int)-2)=true ∧
  ∀ s : Nat, 0<s → s<L → evol x s ((L:Int)-1-s)=false

theorem ordered (L : Nat) : TracePairs.Ordered (read L) L := by
  intro i j hij _
  have pos : j≠0 := by omega
  by_cases h : i=0 <;> simp [read,cell,h,pos] <;> omega

theorem unique_gates (L : Nat) (hL : 2≤L) (base : Row) :
    ∃ x, (TracePairs.Fits (read L) L base (fun i => decide (i=0)) x ∧ Event L x) ∧
      ∀ y, TracePairs.Fits (read L) L base (fun i => decide (i=0)) y → y=x := by
  obtain ⟨x,h,unique⟩ := TracePairs.finite_fibre _ _ (ordered L) base (fun i => decide (i=0))
  refine ⟨x,⟨h,?_,?_⟩,unique⟩
  · simpa [read,cell,evol] using h.2 0 (by omega)
  · intro s pos lt
    simpa [read,cell,show s≠0 by omega] using h.2 s lt

theorem gate_independent (L : Nat) (x y : Row)
    (same : ∀ q, q≤(L:Int)-2 → x q=y q) (black : x ((L:Int)-2)=true)
    (s : Nat) (pos : 0<s) : evol x s ((L:Int)-1-s)=evol y s ((L:Int)-1-s) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [show t.succ=1+t by omega,←evol_restart,←evol_restart]
  apply evol_window
  intro q lo hi
  have bound : q≤(L:Int)-2 := by omega
  by_cases edge : q=(L:Int)-2
  · subst q
    have both := (same ((L:Int)-2) (by omega)).symm.trans black
    simp [evol,rule,black,both,same ((L:Int)-2-1) (by omega)]
  · apply evol_window
    intro z _ hz
    exact same z (by omega)

theorem event_independent (L : Nat) (x y : Row)
    (same : ∀ q, q≤(L:Int)-2 → x q=y q) : Event L x ↔ Event L y := by
  have transfer (a b : Row) (eq : ∀ q, q≤(L:Int)-2 → a q=b q) (h : Event L a) : Event L b :=
    ⟨(eq _ (by omega)).symm.trans h.1,fun s p lt => (gate_independent L a b eq h.1 s p).symm.trans (h.2 s p lt)⟩
  exact ⟨transfer x y same,transfer y x (fun q h => (same q h).symm)⟩

abbrev Word L := Fin L → Bool

private theorem pivot_inj (L : Nat) (i j : Fin L)
    (h : (read L i).pivot=(read L j).pivot) : i=j := by
  apply Fin.ext
  by_cases lt : i.val<j.val
  · have := ordered L i j lt j.isLt; omega
  · by_cases gt : j.val<i.val
    · have := ordered L j i gt i.isLt; omega
    · omega

/-- Change exactly the listed pivot bits. -/
noncomputable def fill {L : Nat} (base : Row) (u : Word L) (q : Int) : Bool := by
  classical
  exact if h : ∃ i : Fin L, (read L i).pivot=q then u (Classical.choose h) else base q

theorem fill_at {L : Nat} (base : Row) (u : Word L) (i : Fin L) :
    fill base u (read L i).pivot = u i := by
  classical
  have h : ∃ j : Fin L, (read L j).pivot=(read L i).pivot := ⟨i,rfl⟩
  simp only [fill,dite_eq_left h]
  exact congrArg u (pivot_inj L _ _ (Classical.choose_spec h))

theorem fill_away {L : Nat} (base : Row) (u : Word L) (q : Int)
    (away : ∀ i, i<L → q≠(read L i).pivot) : fill base u q=base q := by
  classical
  have miss : ¬ ∃ i : Fin L, (read L i).pivot=q := fun ⟨i,eq⟩ => away i i.isLt eq.symm
  simp [fill,miss]

private theorem fits_event {L : Nat} (base : Row) (u : Word L) (h : Event L (fill base u)) :
    TracePairs.Fits (read L) L base (fun i => decide (i=0)) (fill base u) := by
  refine ⟨fill_away base u,?_⟩
  intro i hi
  by_cases zero : i=0
  · simpa [read,cell,evol,zero] using h.1
  · simpa [read,cell,zero] using h.2 i (by omega) hi

/-- There is one successful assignment amongst all 2^L pivot assignments
for every fixed choice of the remaining row, including its last two bits. -/
theorem unique_assignment (L : Nat) (hL : 2≤L) (base : Row) :
    ∃ u : Word L, Event L (fill base u) ∧ ∀ v, Event L (fill base v) → v=u := by
  classical
  obtain ⟨x,⟨hx,event⟩,unique⟩ := unique_gates L hL base
  let u : Word L := fun i => x (read L i).pivot
  have eq : fill base u=x := by
    funext q
    by_cases hits : ∃ i : Fin L, (read L i).pivot=q
    · obtain ⟨i,rfl⟩ := hits
      exact fill_at base u i
    · have away : ∀ i, i<L → q≠(read L i).pivot := fun i hi e => hits ⟨⟨i,hi⟩,e.symm⟩
      exact (fill_away base u q away).trans (hx.1 q away).symm
  refine ⟨u,eq ▸ event,?_⟩
  intro v good
  have same := unique (fill base v) (fits_event base v good)
  funext i
  exact (fill_at base v i).symm.trans (congrFun same (read L i).pivot)

theorem corner_fixed {L : Nat} (base : Row) (u : Word L) (q : Int) (east : (L:Int)-2<q) :
    fill base u q = base q := by
  apply fill_away
  intro i hi
  by_cases h : i=0 <;> simp [read,cell,h] <;> omega

end CornerGates

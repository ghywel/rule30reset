import AcrossColumns
import Ruliology.CellularAutomata.Rule30Diagonals
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
import Ruliology.CellularAutomata.Rule30FeedbackErasure
import Ruliology.CellularAutomata.Rule30EasternRuns

namespace DamageReadout
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30DiagonalWords

/-- Agreement strictly east and disagreement at a moving right edge. -/
def Edge (x y : Int → Bool) (e : Int) : Prop :=
  x e ≠ y e ∧ ∀ j, e < j → x j = y j

def damage (x y : Int → Bool) (t : Nat) (j : Int) : Bool :=
  xor (evol x t j) (evol y t j)

def inner (x y : Int → Bool) (e : Int) (t : Nat) : Bool :=
  damage x y t (e + t - 1)

theorem moving_edge {x y : Int → Bool} {e : Int} (edge : Edge x y e) (t : Nat) :
    Edge (evol x t) (evol y t) (e+t) := by
  induction t with
  | zero => simpa [evol] using edge
  | succ t ih =>
    obtain ⟨ne,eq⟩ := ih
    have same (j : Int) (h : e+t<j) := eq j h
    constructor
    · change rule _ _ _ ≠ rule _ _ _
      simp only [Int.natCast_succ]
      rw [show e+((t:Int)+1)-1=e+t by omega, same (e+((t:Int)+1)) (by omega), same (e+((t:Int)+1)+1) (by omega)]
      revert ne
      cases evol x t (e+t) <;> cases evol y t (e+t) <;>
        cases evol y t (e+((t:Int)+1)) <;> cases evol y t (e+((t:Int)+1)+1) <;> decide
    · intro j hj
      change rule _ _ _ = rule _ _ _
      rw [same (j-1) (by omega),same j (by omega),same (j+1) (by omega)]

/-- The change of the inner damaged bit reads the common exterior bit. -/
theorem read_exterior {x y : Int → Bool} {e : Int} (edge : Edge x y e) (t : Nat) :
    xor (inner x y e (t+1)) (inner x y e t) = !(diag x (e+1) t) := by
  obtain ⟨hne, heq⟩ := moving_edge edge t
  have exterior := heq (e+t+1) (by omega)
  unfold inner damage diag
  rw [show e+((t+1:Nat):Int)-1=e+t by omega, show e+1+(t:Int)=e+t+1 by omega]
  change xor (xor (rule _ _ _) (rule _ _ _)) (xor _ _) = _
  rw [←exterior]
  revert hne
  cases evol x t (e+t) <;> cases evol y t (e+t) <;> cases evol x t (e+t+1) <;>
    cases evol x t (e+t-1) <;> cases evol y t (e+t-1) <;> decide

/-- Exactly which starting-row cells force k+1 toggles (b=false) or
holds (b=true), from any age s of a pair with a rightmost difference. -/
theorem uniform_run {x y : Int → Bool} {e : Int} (edge : Edge x y e) (s k : Nat) (b : Bool) :
    (∀ d : Nat, d≤k → xor (inner x y e (s+d+1)) (inner x y e (s+d)) = !b) ↔
    evol x s (e+s+1)=b ∧ (∀ u : Nat, 1≤u → u≤2*k → evol x s (e+s+1+u)=false) := by
  simp only [read_exterior edge, Bool.not_inj_iff]
  have at_d (d : Nat) : diag x (e+1) (s+d) = evol x (s+d) (e+s+1+d) := by
    unfold diag; congr 1; omega
  simp only [at_d]
  constructor
  · intro h
    have first := h 0 (by omega)
    simp at first
    exact ⟨first,(MarksAcrossColumns.constant_diagonal x s (e+s+1) k).mp
      (fun d hd => (h d hd).trans first.symm)⟩
  · rintro ⟨first,white⟩ d hd
    exact ((MarksAcrossColumns.constant_diagonal x s (e+s+1) k).mpr white d hd).trans first

/-- Two successive single-flip experiments: {0} to {0,1}, then
{0,1} to the first singleton row {-1,0,1}. -/
def middle (p : Int) : Bool := decide (p=0 ∨ p=1)
def east (t : Nat) (j : Int) := damage seed middle t j
def west (t : Nat) (j : Int) := damage middle (evol seed 1) t j
def hearing (j : Int) (t : Nat) := xor (east t j) (west t j)

theorem single_flips (p : Int) :
    (xor (seed p) (middle p) = decide (p=1)) ∧
    (xor (middle p) (evol seed 1 p) = decide (p= -1)) := by
  simp only [evol, seed, middle, rule]
  by_cases a : p=0 <;> by_cases b : p=1 <;> by_cases c : p= -1 <;>
    simp_all [show (p-1=0) ↔ (p=1) by omega,show (p+1=0) ↔ (p= -1) by omega]

private theorem example_edge : Edge middle (evol seed 1) (-1) := by
  constructor
  · decide
  · intro j hj
    have eq := (single_flips j).2
    simp only [show j≠ -1 by omega, decide_false] at eq
    revert eq; cases middle j <;> cases evol seed 1 j <;> decide

private theorem middle_tip (t : Nat) : diag middle 1 t=true := by
  have outer : Edge middle (fun _ => false) 1 := by
    constructor
    · decide
    · intro j hj; simp [middle,show j≠0 by omega,show j≠1 by omega]
  have white (n : Nat) (j : Int) : evol (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => simp [evol,ih,rule]
  have ne := (moving_edge outer t).1
  rw [white] at ne
  unfold diag; cases h : evol middle t (1+t) <;> simp_all

private theorem exterior_flips (t : Nat) : diag middle 0 (t+1) = !(diag middle 0 t) := by
  rw [diag_succ,show (0:Int)+1=1 by decide,middle_tip]
  cases diag middle 0 t <;> rfl

/-- The prize-sensitive pair itself has period four on its inner moving strip:
two white, two black, repeating. -/
theorem named_edge_clock :
    let a := inner middle (evol seed 1) (-1)
    a 0=false ∧ a 1=false ∧ ∀ t, a (t+2) = !(a t) := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  have one := read_exterior example_edge t
  have two := read_exterior example_edge (t+1)
  change xor _ _ = !(diag middle 0 t) at one
  change xor _ _ = !(diag middle 0 (t+1)) at two
  rw [exterior_flips] at two
  revert one two
  cases inner middle (evol seed 1) (-1) (t+2) <;>
    cases inner middle (evol seed 1) (-1) (t+1) <;>
    cases inner middle (evol seed 1) (-1) t <;> cases diag middle 0 t <;> decide

theorem hearing_difference (j : Int) (t : Nat) :
    hearing j t = xor (cell t j) (cell (t+1) j) := by
  unfold hearing east west damage
  rw [Rule30ZeroBoundaryBarriers.evol_restart, evol_seed, evol_seed, Nat.add_comm 1 t]
  cases cell t j <;> cases evol middle t j <;> cases cell (t+1) j <;> rfl

def window (f : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | p+1 => xor (window f t p) (f (t+p))

theorem hearing_window (j : Int) (t p : Nat) :
    window (hearing j) t p = xor (cell t j) (cell (t+p) j) := by
  induction p with
  | zero => simp [window]
  | succ p ih =>
    rw [window,ih,hearing_difference]
    cases cell t j <;> cases cell (t+p) j <;> cases cell (t+p+1) j <;> rfl

theorem problem1_iff_hearing :
    Rule30Prize.Problem1 ↔ ∀ p : Nat, 0<p → ∀ T : Nat, ∃ t, T≤t ∧ window (hearing 0) t p=true := by
  unfold Rule30Prize.Problem1 Rule30Prize.center EventuallyPeriodic
  simp only [hearing_window]
  constructor
  · intro no p pos T
    apply Classical.byContradiction
    intro missing
    apply no
    refine ⟨T,p,pos,fun t ht => ?_⟩
    have off : xor (cell t 0) (cell (t+p) 0) ≠ true := fun on => missing ⟨t,ht,on⟩
    revert off; cases cell t 0 <;> cases cell (t+p) 0 <;> decide
  · intro h ⟨T,p,pos,per⟩
    obtain ⟨t,ht,on⟩ := h p pos T
    rw [per t ht] at on
    simp at on

/-- Lowry's erased eastern flip includes the singleton's site zero. -/
theorem silent_east (j : Int) (hj : j≤0) (t : Nat) : east t j=false := by
  open Rule30FiniteConfigs Rule30FeedbackErasure in
    have a : seed = shiftConfig single 1 := by
      funext p
      simp [shiftConfig,single_support,seed,show p+1=1 ↔ p=0 by omega]
    have b : middle = shiftConfig double 1 := by
      funext p
      simp [shiftConfig,double_support,middle,show p+1=1 ↔ p=0 by omega,
        show p+1=2 ↔ p=1 by omega]
    have eq := (same_actual_up_to_col_one_and_sharp_at_two (fun _ => false) [] t).1 (j+1) (by omega)
    simp [east,damage,a,b,evol_shiftConfig,eq]

theorem named_flip (j : Int) (hj : j≤0) (t : Nat) :
    west t j = xor (cell t j) (cell (t+1) j) := by
  simpa [hearing,silent_east j hj t] using hearing_difference j t

/-- Core specialization of the kit's stripe-seed picture (n=1). -/
private theorem middle_behind (t : Nat) (j : Int) (hj : j<t) : evol middle t j=cell t j := by
  have opposite (a : Nat) : diag middle 0 a = !(Rule30Diagonals.R 1 a) := by
    induction a with
    | zero => decide
    | succ a ih => rw [exterior_flips,Rule30Diagonals.R_one_succ,ih]
  induction t generalizing j with
  | zero => simp [evol,cell,middle,show j≠1 by omega]
  | succ t ih =>
    change rule _ _ _ = rule _ _ _
    rw [ih (j-1) (by omega)]
    by_cases deep : j+1<(t:Int)
    · rw [ih j (by omega),ih (j+1) deep]
    · have tip := Rule30Diagonals.R_zero t
      change cell t ((t:Int)-0)=true at tip
      rw [Int.sub_zero] at tip
      have black := middle_tip t
      change evol middle t (1+t)=true at black
      rw [Int.add_comm 1] at black
      by_cases edge : j=(t:Int)
      · subst j; simp [rule,black,tip]
      · have pos : j+1=(t:Int) := by omega
        have opp := opposite t
        change evol middle t (0+t)= !(cell t ((t:Int)-1)) at opp
        rw [Int.zero_add,show (t:Int)-1=j by omega] at opp
        rw [ih j (by omega),pos,opp,tip]
        cases cell t j <;> rfl

/-- Everywhere on and behind the rightmost damaged site the entire
damage diagram equals the time difference of the singleton diagram. -/
theorem cone_identity (t : Nat) (j : Int) (inCone : j<t) :
    west t j = xor (cell t j) (cell (t+1) j) := by
  unfold west damage
  rw [middle_behind t j inCone,Rule30ZeroBoundaryBarriers.evol_restart,evol_seed,Nat.add_comm 1 t]

theorem whole_row (t : Nat) (j : Int) :
    west t j = if j < (t:Int) then xor (cell t j) (cell (t+1) j) else false := by
  split
  · exact cone_identity t j (by assumption)
  · have eq := (moving_edge example_edge t).2 j (by omega)
    simp [west,damage,eq]

theorem problem1_iff_single_flip :
    Rule30Prize.Problem1 ↔ ∀ p : Nat, 0<p → ∀ T : Nat, ∃ t, T≤t ∧
      window (fun u => west u 0) t p=true := by
  have eq : hearing 0 = fun u => west u 0 := by funext t; simp [hearing,silent_east 0 (by decide) t]
  rw [←eq]; exact problem1_iff_hearing

/-- At a disagreeing site select the copy whose centre is white. Its eastern
bit and the damage one site west decide whether the disagreement persists. -/
theorem persistence (x y : Int → Bool) (t : Nat) (j : Int) (h : damage x y t j=true) :
    damage x y (t+1) j=true ↔
      damage x y t (j-1) = (if evol x t j then evol y t (j+1) else evol x t (j+1)) := by
  unfold damage at *
  change xor (rule _ _ _) (rule _ _ _)=true ↔ _
  revert h
  cases evol x t (j-1) <;> cases evol y t (j-1) <;> cases evol x t j <;>
    cases evol y t j <;> cases evol x t (j+1) <;> cases evol y t (j+1) <;> decide

theorem heard_arbitrarily_late (j : Int) (T : Nat) :
    ∃ t, T≤t ∧ west t j=true := by
  apply Classical.byContradiction
  intro missing
  apply Rule30Prize.no_column_eventually_constant j
  let S := T+j.toNat+1
  have inside : j<(S:Int) := by dsimp [S]; omega
  have after : T≤S := by dsimp [S]; omega
  refine ⟨S,cell S j,?_⟩
  have tail : ∀ d, cell (S+d) j=cell S j := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have off : xor (cell (S+d) j) (cell (S+d+1) j) ≠ true := by
        rw [←cone_identity (S+d) j (by omega)]; exact fun on => missing ⟨S+d,by omega,on⟩
      have same : cell (S+d+1) j=cell (S+d) j := by
        revert off; cases cell (S+d) j <;> cases cell (S+d+1) j <;> decide
      exact same.trans ih
  intro t ht
  simpa only [show S+(t-S)=t by omega] using tail (t-S)

theorem periodic_iff_damage (j : Int) :
    EventuallyPeriodic (fun t => cell t j) ↔ EventuallyPeriodic (fun t => west t j) := by
  constructor
  · rintro ⟨T,p,pos,per⟩
    change ∀ t, T≤t → cell (t+p) j=cell t j at per
    refine ⟨T+j.toNat+1,p,pos,fun t ht => ?_⟩
    change west (t+p) j = west t j
    rw [cone_identity (t+p) j (by omega),cone_identity t j (by omega),
      per _ (by omega),show t+p+1=t+1+p by omega,per _ (by omega)]
  · rintro ⟨T,p,pos,per⟩
    let S := T+j.toNat+1
    have inside : j<(S:Int) := by dsimp [S]; omega
    have after : T≤S := by dsimp [S]; omega
    have accum (k : Nat) : cell (S+(k+1)) j=xor (cell (S+k) j) (west (S+k) j) := by
      rw [cone_identity (S+k) j (by omega)]
      cases cell (S+k) j <;> cases cell (S+k+1) j <;> rfl
    have clock (k : Nat) : west (S+(k+p)) j=west (S+k) j := by
      simpa only [Nat.add_assoc] using per (S+k) (by omega)
    have double := Rule30Diagonals.xor_accum_periodic (x:=fun k => cell (S+k) j)
      (g:=fun k => west (S+k) j) accum clock
    refine ⟨S,2*p,by omega,fun t ht => ?_⟩
    simpa only [←Nat.add_assoc,show S+(t-S)=t by omega] using double (t-S)

theorem at_most_one_periodic_damage (i j : Int) (ne : i≠j) :
    ¬ (EventuallyPeriodic (fun t => west t i) ∧ EventuallyPeriodic (fun t => west t j)) :=
  fun ⟨a,b⟩ => Rule30Jen.jen i j ne ⟨(periodic_iff_damage i).mpr a,(periodic_iff_damage j).mpr b⟩

/-- A white damage window is exactly a constant singleton window one tick longer. -/
theorem quiet_iff_constant (j : Int) (hj : j≤0) (s n : Nat) :
    (∀ d : Nat, d<n → west (s+d) j=false) ↔
    ∀ d : Nat, d≤n → cell (s+d) j=cell s j := by
  constructor
  · intro off d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have eq := off d (by omega)
      rw [named_flip j hj] at eq
      have same : cell (s+d+1) j=cell (s+d) j := by
        revert eq; cases cell (s+d) j <;> cases cell (s+d+1) j <;> decide
      exact same.trans (ih (by omega))
  · intro same d hd
    rw [named_flip j hj,same d (by omega),show s+d+1=s+(d+1) by omega,same (d+1) (by omega)]
    simp

theorem eastern_iff_quiet (j : Int) (hj : j≤0) :
    Rule30EasternRuns.Eastern seed ↔
    ∀ n : Nat, ∃ s, ∀ d : Nat, d<n → west (s+d) j=false := by
  rw [Rule30EasternRuns.eastern_iff_solid seed j]
  constructor
  · intro solid n
    obtain ⟨s,b,h⟩ := solid (n+1)
    have same (d : Nat) (hd : d≤n) : cell (s+d) j=b := by simpa only [evol_seed] using h d (by omega)
    refine ⟨s,(quiet_iff_constant j hj s n).mpr (fun d hd => (same d hd).trans ?_)⟩
    simpa only [Nat.add_zero] using (same 0 (by omega)).symm
  · intro quiet n
    obtain ⟨s,h⟩ := quiet n
    exact ⟨s,cell s j,fun d hd => by rw [evol_seed]; exact (quiet_iff_constant j hj s n).mp h d (by omega)⟩

theorem marks_in_damage {s l k : Nat}
    (chain : ∀ d : Nat, d≤k → MarksAcrossColumns.MarkAt seed s (-(k:Int)+d) (l+d)) :
    (∀ d : Nat, d+1<k → west (s+l+d) 0=false) ∧
    (∀ d : Nat, d+1=k → west (s+l+d) 0=true) := by
  obtain ⟨before,last⟩ := MarksAcrossColumns.centre_crossing chain
  simp only [evol_seed] at before last
  constructor
  · intro d hd
    rw [named_flip 0 (by decide),before d (by omega),show s+l+d+1=s+l+(d+1) by omega,before (d+1) hd]
    rfl
  · intro d hd
    rw [named_flip 0 (by decide),before d (by omega),show s+l+d+1=s+l+k by omega,last]
    rfl

end DamageReadout

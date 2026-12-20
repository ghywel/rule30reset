module
public import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# A compulsory ten-tick return under centre alternation

State 50 in the kit's E2 automaton records a kick after a gap of five
white-centre samples. Away from such gaps, every long path agrees with
itself twelve ticks later in the interior. The masked Jen window forces
a disagreement in every doubling interval.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GapFive

open Rule30PeriodTwoWidth13 Rule30Jen

/-- Follow paths avoiding state 50. A path of 50 transitions must agree
at transitions 21 and 33. The register stores the first kick, then
records whether comparison has succeeded. -/
def scan (q : Nat) (r : Bool) : Nat → Bool
  | 0 => r
  | n+1 => [false,true].all fun k =>
      match delta 1 q k with
      | none => true
      | some q' => q' == 50 ||
        scan q' (if n == 29 then k else if n == 17 then r == k else r) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem scan_check : (List.range 60).all (fun q => scan q false 50) = true := by
  decide +kernel

theorem readscan {q : Nat → Nat} {k : Nat → Bool}
    (step : ∀ j, delta 1 (q j) (k (j+1)) = some (q (j+1)))
    {s : Nat} (absent : ∀ i, s < i → i ≤ s+50 → q i ≠ 50)
    (h : k (s+21) ≠ k (s+33)) :
    ∀ (n : Nat), ∀ i, s ≤ i → i+n = s+50 →
    scan (q i) (if 29 < n then false else if 17 < n then k (s+21) else false) n = false := by
  intro n
  induction n with
  | zero => intro i _hi hi; rfl
  | succ n ih =>
    intro i ilo hi
    apply Bool.eq_false_iff.mpr
    intro ok
    rw [scan] at ok
    have mem : k (i+1) ∈ [false,true] := by cases k (i+1) <;> simp
    have b := List.all_eq_true.mp ok _ mem
    rw [step i] at b
    simp only [Bool.or_eq_true, beq_iff_eq] at b
    have chosen := b.resolve_left (absent (i+1) (by omega) (by omega))
    have reg : (if (n = 29) then k (i+1)
        else if (n = 17) then
          ((if 29 < n+1 then false else if 17 < n+1 then k (s+21) else false) == k (i+1))
        else (if 29 < n+1 then false else if 17 < n+1 then k (s+21) else false)) =
        (if 29 < n then false else if 17 < n then k (s+21) else false) := by
      by_cases a : n=29
      · subst n; rw [show i+1=s+21 by omega]; rfl
      by_cases b : n=17
      · subst n; rw [show i+1=s+33 by omega]; simp [h]
      simp only [ite_eq_right a, ite_eq_right b]
      by_cases x : 29 < n
      · simp [x,show 29 < n+1 by omega]
      by_cases y : 17 < n
      · simp [x,y,show ¬ 29 < n+1 by omega,show 17 < n+1 by omega]
      simp [x,y,show ¬ 29 < n+1 by omega,show ¬ 17 < n+1 by omega]
    rw [reg, ih (i+1) (by omega) (by omega)] at chosen
    contradiction

theorem encounter {q : Nat → Nat} {k : Nat → Bool}
    (lt : ∀ i, q i < 60)
    (step : ∀ j, delta 1 (q j) (k (j+1)) = some (q (j+1)))
    {s : Nat} (h : k (s+21) ≠ k (s+33)) :
    ∃ i, s < i ∧ i ≤ s+50 ∧ q i = 50 := by
  apply Classical.byContradiction
  intro none
  have r := readscan step (s:=s) (fun i hi up hit => none ⟨i,hi,up,hit⟩) h 50 s (Nat.le_refl _) rfl
  have ok := List.all_eq_true.mp scan_check _ (List.mem_range.mpr (lt s))
  exact Bool.noConfusion (ok.symm.trans r)

/-- The counter of elapsed ticks increments between kicks. -/
theorem counter {u v : Nat} {b : Bool} (hu : u < 60) (h : delta 1 u b = some v) :
    (b = true ↔ v % 10 = 0) ∧ (0 < v % 10 → v % 10 = u % 10 + 1) ∧
    (v = 50 → u % 10 = 9) := by
  have check : (List.range 60).all (fun i => [false,true].all fun j =>
    match delta 1 i j with
    | none => true
    | some l => decide ((j = true ↔ l % 10 = 0) ∧ (0 < l % 10 → l % 10 = i % 10 + 1) ∧
                        (l = 50 → i % 10 = 9))) = true := by decide +kernel
  have mem : b ∈ [false,true] := by cases b <;> simp
  have g := List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_range.mpr hu)) _ mem
  rw [h] at g
  exact of_decide_eq_true g

def Gap (k : Nat → Bool) (n : Nat) : Prop :=
  k n = true ∧ (∀ i, 0 < i → i < 10 → k (n+i) = false) ∧ k (n+10) = true

theorem gap_of_state {q : Nat → Nat} {k : Nat → Bool}
    (lt : ∀ i, q i < 60)
    (step : ∀ j, delta 1 (q j) (k (j+1)) = some (q (j+1)))
    {n : Nat} (pos : 0 < n) (h : q (n+10) = 50) : Gap k n := by
  have count (i : Nat) := counter (lt i) (step i)
  have last : q (n+9) % 10 = 9 := (count (n+9)).2.2 h
  have all (j : Nat) (hj : j ≤ 9) : q (n+(9-j)) % 10 = 9-j := by
    induction j with
    | zero => exact last
    | succ j ih =>
      specialize ih (by omega)
      have g := (count (n+(9-(j+1)))).2.1
      rw [show n+(9-(j+1))+1=n+(9-j) by omega] at g
      omega
  have m (j : Nat) (hj : j ≤ 9) : k (n+j) = true ↔ j=0 := by
    have e := (count (n+j-1)).1
    rw [show n+j-1+1=n+j by omega] at e
    have g := all (9-j) (by omega)
    rw [show 9-(9-j)=j by omega] at g
    rw [e,g]
  refine ⟨(m 0 (by decide)).mpr rfl,fun i lo hi => ?_,(count (n+9)).1.mpr ?_⟩
  · exact Bool.eq_false_iff.mpr (fun b => by have := (m i (by omega)).mp b; omega)
  · rw [show n+9+1=n+10 by omega,h]

def pulses (t : Nat) : Bool := kick (node t)

theorem automaton {T : Nat} (clock : AltFrom T) :
    ∃ b, T ≤ b ∧ ∃ q : Nat → Nat, (∀ j, q j < 60) ∧
      ∀ j, delta 1 (q j) (pulses (b+(j+1))) = some (q (j+1)) := by
  have hp := path_run (fun n => node (T + n)) (node_lt _) (fun n => by
    simpa [Nat.add_assoc] using strip_path clock n)
  obtain ⟨n0, mm, _, hrun⟩ := hp
  have h1 : mm = 1 := Classical.byContradiction fun h1 => not_pure4 clock n0 mm h1 hrun
  subst mm
  obtain ⟨q,hq⟩ := choose_states hrun
  refine ⟨T+n0,by omega,q,fun j => (hq j).2,fun j => ?_⟩
  have h := (hq (j+1)).1
  rw [run_succ,(hq j).1] at h
  simpa [pulses,Nat.add_assoc] using h

theorem break12 {T : Nat} (clock : AltFrom T) (a : Nat) (ha : T+12 ≤ a) :
    ∃ s, a ≤ s ∧ s < 2*a ∧ pulses s ≠ pulses (s-12) := by
  have per (t : Nat) (ht : T ≤ t) : cell (t+12) 0 = cell t 0 := by
    let j := (t-T)/2
    rcases (show t=T+2*j ∨ t=T+2*j+1 by dsimp [j]; omega) with e|e
    · rw [show t+12=T+2*(j+6) by omega,(clock _).1,e,(clock _).1]
    · rw [show t+12=T+2*(j+6)+1 by omega,(clock _).2,e,(clock _).2]
  obtain ⟨s,hs,lt,w,miss⟩ := Rule30MaskedJen.periodic_window (by decide : 0<12) per a ha
  have w' := per (s-12) (by omega)
  rw [show s-12+12=s by omega, w] at w'
  refine ⟨s,hs,lt,?_⟩
  simpa [pulses,kick_node,Rule30Prize.center,w,← w'] using miss

/-- Under centre alternation, every sufficiently late interval [a, 2a+103)
contains a pair of consecutive pulses ten ticks apart. -/
theorem deadline {T : Nat} (clock : AltFrom T) :
    ∃ b, T ≤ b ∧ ∀ a, b ≤ a → ∃ t, a ≤ t ∧ t+10 < 2*a+103 ∧ Gap pulses t := by
  obtain ⟨b,hb,q,lt,step⟩ := automaton clock
  refine ⟨b,hb,fun a ha => ?_⟩
  obtain ⟨s,lo,hi,miss⟩ := break12 clock (a+43) (by omega)
  let j := s-33-b
  let k := fun n => pulses (b+n)
  have split : k (j+21) ≠ k (j+33) := by
    unfold k
    rw [show b+(j+21)=s-12 by dsimp [j]; omega, show b+(j+33)=s by dsimp [j]; omega]
    exact Ne.symm miss
  obtain ⟨i,low,high,e⟩ := encounter lt (k:=k) step split
  have pos : 10 < i := by unfold j at low; omega
  let n := i-10
  have hit : q (n+10) = 50 := by rw [show n+10=i by unfold n; omega,e]
  have g := gap_of_state lt (k:=k) step (n:=n) (by unfold n; omega) hit
  unfold j at low high
  refine ⟨b+n,by unfold n; omega,by unfold n; omega,?_⟩
  simpa [k,Gap,Nat.add_assoc] using g

end Ruliology.CellularAutomata.Rule30GapFive

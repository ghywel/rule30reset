module
public import EntryStreams

/-!
# Recovering the centre from readings which omit it

The next disagreement of the two channels opens a backward calculation.
The single seed supplies such ticks after every cutoff. Under a proposed
clock one white phase has one constant channel and another channel that
is not even eventually periodic along that very phase.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EntryRecovery
open Rule30Jen Rule30Realization Rule30EntryStreams

/-- Comparing the channels exposes the eastern bit. -/
theorem east (b : Bool) (t : Nat) :
    (channel b t ^^ channel (!b) t) = cell t 1 := by
  unfold channel reading
  cases b <;> cases cell t 1 <;> simp

/-- At a white centre the unselected reading is exactly the western neighbour. -/
theorem other {t : Nat} (h : cell t 0 = false) :
    channel (!(cell (t+2) 0)) t = cell t (-1) := by
  have fixed : channel (cell (t+2) 0) t = (cell t 0 ^^ cell (t+1) 0) := selected (cell t)
  rw [h] at fixed
  have eq := east (cell (t+2) 0) t
  rw [fixed] at eq
  change ((false ^^ rule (cell t (-1)) (cell t 0) (cell t 1)) ^^
    channel (!(cell (t+2) 0)) t) = cell t 1 at eq
  rw [h] at eq
  revert eq
  generalize cell t (-1) = a
  generalize cell t 1 = b
  generalize channel (!(cell (t+2) 0)) t = c
  cases a <;> cases b <;> cases c <;> decide

/-- A channel disagreement at t tells us the centre at t from the
channel difference at t+1. -/
theorem pin {t : Nat} (h : channel false t ≠ channel true t) :
    cell t 0 = (!(channel false (t+1) ^^ channel true (t+1))) := by
  have e : cell t 1 = true := by
    rw [← east false t]
    change (channel false t ^^ channel true t) = true
    revert h
    cases channel false t <;> cases channel true t <;> decide
  change cell t 0 = (!(channel false (t+1) ^^ channel (!false) (t+1)))
  rw [east false (t+1)]
  change cell t 0 = (!rule (cell t 0) (cell t 1) (cell t 2))
  rw [e]
  cases cell t 0 <;> rfl

private theorem back (t : Nat) :
    cell t 0 = (if channel false t = channel true t then channel false t ^^ cell (t+1) 0
      else !(channel false (t+1) ^^ channel true (t+1))) := by
  split
  · rename_i eq
    have h : channel (cell (t+2) 0) t = (cell t 0 ^^ cell (t+1) 0) := selected (cell t)
    have g : channel (cell (t+2) 0) t = channel false t := by
      cases cell (t+2) 0
      · rfl
      exact eq.symm
    rw [← g,h,xor_xor_cancel]
  · exact pin (by assumption)

/-- Agreement of the channel records through offset n+1 and a channel
disagreement at offset n force the entire preceding centre segment. -/
theorem recover (a b n : Nat)
    (same : ∀ i, i ≤ n+1 → ∀ j, channel j (a+i) = channel j (b+i))
    (hit : channel false (a+n) ≠ channel true (a+n)) :
    ∀ i, i ≤ n → cell (a+i) 0 = cell (b+i) 0 := by
  intro i hi
  suffices ∀ d i, i+d=n → cell (a+i) 0 = cell (b+i) 0 from this (n-i) i (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have eq : k=n := by omega
    subst k
    have hit' : channel false (b+n) ≠ channel true (b+n) := by
      rwa [← same _ (by omega),← same _ (by omega)]
    rw [pin hit,pin hit',Nat.add_assoc,Nat.add_assoc,same (n+1) (by omega),
      same (n+1) (by omega)]
  | succ d ih =>
    intro k hk
    rw [back (a+k),back (b+k),Nat.add_assoc,Nat.add_assoc,
      same k (by omega),same k (by omega),same (k+1) (by omega),same (k+1) (by omega),
      ih (k+1) (by omega)]

theorem late (s : Nat) : ∃ t ≥ s, channel false t ≠ channel true t := by
  apply Classical.byContradiction
  intro no
  apply Rule30Prize.no_column_eventually_constant 1
  refine ⟨s,false,?_⟩
  intro t ht
  have h : channel false t = channel true t := Classical.byContradiction fun ne => no ⟨t,ht,ne⟩
  rw [← east false t,h]
  simp

/-- At least one fixed channel lacks an eventual period, with no
assumption on the centre. -/
theorem noPair (f : EventuallyPeriodic (channel false))
    (g : EventuallyPeriodic (channel true)) : False := by
  obtain ⟨s,p,pos,h,k⟩ := common_period f g
  have both (t) (ht : s ≤ t) (b) : channel b (t+p) = channel b t := by
    cases b
    · exact h _ ht
    exact k _ ht
  apply not_adjacent 0
  · refine ⟨s,p,pos,?_⟩
    intro t ht
    obtain ⟨u,hu,hit⟩ := late t
    have H : ∀ i, i ≤ u-t+1 → ∀ j, channel j (t+i) = channel j (t+p+i) := by
      intro i _ j
      rw [show t+p+i=t+i+p by omega]
      exact (both _ (by omega) j).symm
    rw [← show t+(u-t)=u by omega] at hit
    exact (recover t (t+p) (u-t) H hit 0 (by omega)).symm
  · refine ⟨s,p,pos,?_⟩
    intro t ht
    change cell (t+p) 1 = cell t 1
    rw [← east false (t+p),← east false t,both _ ht,both _ ht]

private theorem merge {f : Nat → Bool} {s p : Nat} (hp : 0 < p)
    (each : ∀ r < p, EventuallyPeriodic (fun k => f (s+r+k*p))) :
    EventuallyPeriodic f := by
  have uniform (n : Nat) (le : n ≤ p) : ∃ T P : Nat, 0 < P ∧
      ∀ r < n, ∀ k ≥ T, f (s+r+(k+P)*p) = f (s+r+k*p) := by
    induction n with
    | zero => exact ⟨0,1,by decide,fun r hr => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨a,u,hu,U⟩ := ih (by omega)
      obtain ⟨b,v,hv,V⟩ := each n le
      refine ⟨max a b,u*v,Nat.mul_pos hu hv,?_⟩
      intro r hr k hk
      by_cases h : r=n
      · subst r; exact periodic_mul (f := fun j => f (s+n+j*p)) (T := b) (P := v) V u k (by omega)
      rw [Nat.mul_comm u v]
      exact periodic_mul (f := fun j => f (s+r+j*p)) (U r (by omega)) v k (by omega)
  obtain ⟨T,P,pos,H⟩ := uniform p (by omega)
  refine ⟨s+T*p,P*p,Nat.mul_pos pos hp,?_⟩
  intro t ht
  let r := (t-s)%p
  let k := (t-s)/p
  have kr : s+r+k*p=t := by
    have div := Nat.mod_add_div (t-s) p
    rw [Nat.mul_comm p] at div
    unfold k r
    omega
  have bound : T ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have eq := H r (Nat.mod_lt _ hp) k bound
  rw [Nat.add_mul,← Nat.add_assoc,kr] at eq
  exact eq

/-- Under a clock, a single fixed *white* phase has one channel fixed
from its first tick and the other aperiodic along the progression. -/
theorem phase {s p : Nat} (hp : 0 < p)
    (clock : ∀ t, s ≤ t → cell (t+p) 0 = cell t 0) :
    ∃ r < p, cell (s+r) 0 = false ∧
      (∀ k, channel (cell (s+r+2) 0) (s+r+k*p) = cell (s+r+1) 0) ∧
      ¬ EventuallyPeriodic (fun k => channel (!(cell (s+r+2) 0)) (s+r+k*p)) := by
  obtain ⟨r,hr,aper⟩ : ∃ r < p, ¬ EventuallyPeriodic (fun k => cell (s+r+k*p) (-1)) := by
    apply Classical.byContradiction
    intro no
    exact not_adjacent (-1) (merge (f := fun t => cell t (-1)) (s := s) hp
      (fun r hr => Classical.byContradiction fun n => no ⟨r,hr,n⟩)) ⟨s,p,hp,clock⟩
  have atPhase (k j : Nat) : cell (s+r+k*p+j) 0 = cell (s+r+j) 0 := by
    rw [show s+r+k*p+j = s+r+j+k*p by omega]
    exact periodic_mul (f := fun t => cell t 0) clock _ _ (by omega)
  have start (k : Nat) : cell (s+r+k*p) 0 = cell (s+r) 0 := atPhase k 0
  have gate (k : Nat) :
      rule (cell (s+r+k*p) (-1)) (cell (s+r) 0) (cell (s+r+k*p) 1) = cell (s+r+1) 0 := by
    have eq := atPhase k 1
    change rule (cell (s+r+k*p) (-1)) (cell (s+r+k*p) 0) (cell (s+r+k*p) 1) = _ at eq
    rw [← start k]
    exact eq
  have white : cell (s+r) 0 = false := by
    cases c : cell (s+r) 0
    · rfl
    exfalso
    apply aper
    apply Rule30Prize.eventuallyPeriodic_of_const (T := 0) (b := !(cell (s+r+1) 0))
    intro k _
    have h := gate k
    rw [c] at h
    change cell (s+r+k*p) (-1) = _
    rw [← h]
    cases cell (s+r+k*p) (-1) <;> rfl
  have fixed (k : Nat) :
      channel (cell (s+r+2) 0) (s+r+k*p) = cell (s+r+1) 0 := by
    have h : channel (cell (s+r+k*p+2) 0) (s+r+k*p) =
        (cell (s+r+k*p) 0 ^^ cell (s+r+k*p+1) 0) := selected (cell (s+r+k*p))
    rw [atPhase k 2,atPhase k 1] at h
    rw [h,start k,white]
    simp
  refine ⟨r,hr,white,fixed,?_⟩
  intro periodic
  apply aper
  have eq (k) : cell (s+r+k*p) (-1) = channel (!(cell (s+r+2) 0)) (s+r+k*p) := by
    have h := other (t := s+r+k*p) ((start k).trans white)
    rw [atPhase k 2] at h
    exact h.symm
  exact (show (fun k => cell (s+r+k*p) (-1)) =
    (fun k => channel (!(cell (s+r+2) 0)) (s+r+k*p)) from funext eq).symm ▸ periodic

end Ruliology.CellularAutomata.Rule30EntryRecovery

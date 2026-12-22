module
public import Wave
public import Rule30ConstantSpectrum

/-!
# The basin of the five-phase wave

Any row reaching the wave is spatially periodic from the outset. For
a supplied positive period a single bounded-time test suffices. Two
different completions of the same western half cannot both pass the
test, even with different periods, entry dates and wave phases.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords

open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Row Period Nonconstant period_ancestor)
open Rule30PeriodicPreimageDepth (snapshot snapshot_same)
open Rule30ZeroBoundaryBarriers (evol_restart)
open Rule30Settling (Agrees periodic_unique)
open Rule30ConstantSpectrum (Least least_descent via_transient)

variable {x y : Row} {p t : Nat} {r : Int}

private theorem wave_later (h : Wave (evol x t)) {u : Nat} (le : t ≤ u) :
    Wave (evol x u) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact h
  | succ d ih => exact wave_step (ih (by omega))

/-- The supplied period need not be least. Repetition of a ring
snapshot before entry would give an earlier entry. -/
theorem wave_ring_iff (pos : 0 < p) (per : Period x p) :
    (∃ t, Wave (evol x t)) ↔ Wave (evol x (2^p)) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨d,h⟩
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases early : d ≤ 2^p
    · exact wave_later h early
    obtain ⟨a,b,lt,fit,hit⟩ := Rule30Jen.pigeonhole p (snapshot x p)
      (fun n => by simp [snapshot])
    have past := snapshot_same pos per hit
    have same : evol x (a+(d-b)) = evol x d := by
      funext j
      rw [←evol_restart,past,evol_restart,show b+(d-b)=d by omega]
    exact ih (a+(d-b)) (by omega) (same.symm ▸ h)

private theorem wave_five (h : Wave x) : Least x 5 ∧ Nonconstant x := by
  obtain ⟨s,f⟩ := h
  have witness (i : Int) : x (i-s) = decide (i%5 < 3) := by rw [f,Int.sub_add_cancel]
  refine ⟨⟨by decide,?_,?_⟩,⟨0-s,3-s,by rw [witness,witness];decide⟩⟩
  · intro i
    rw [f,f,show (i+(↑(5:Nat):Int)+s)%5 = (i+s)%5 by omega]
  intro q pos per
  have a := per (0-s)
  have b := per (2-s)
  rw [f,f,Bool.eq_iff_iff] at a b
  simp only [decide_eq_true_eq] at a b
  omega

/-- A time-t ancestor of any wave phase has 5 times 2^t as a period. -/
theorem wave_ancestor (h : Wave (evol x t)) : Period x (5*2^t) := by
  obtain ⟨a,b⟩ := wave_five h
  rw [Nat.mul_comm]
  exact period_ancestor x t a.1 a.2.1 b

/-- Entry in the wave basin from the initial row and a bounded ring test. -/
theorem wave_basin_iff (x : Row) :
    (∃ t, Wave (evol x t)) ↔
      ∃ k p : Nat, p=5*2^k ∧ 0<p ∧ Period x p ∧ Wave (evol x (2^p)) := by
  constructor
  · rintro ⟨t,h⟩
    have pos : 0 < 5*2^t := Nat.mul_pos (by decide) (Nat.two_pow_pos t)
    exact ⟨t,_,rfl,pos,wave_ancestor h,(wave_ring_iff pos (wave_ancestor h)).mp ⟨t,h⟩⟩
  rintro ⟨_,p,_,_,_,h⟩
  exact ⟨2^p,h⟩

/-- There is at most one eastern completion reaching the wave. -/
theorem wave_unique (a : ∃ t, Wave (evol x t)) (b : ∃ t, Wave (evol y t))
    (agree : Agrees x y r) : x=y := by
  obtain ⟨_,_,_,pa,ha,_⟩ := (wave_basin_iff x).mp a
  obtain ⟨_,_,_,pb,hb,_⟩ := (wave_basin_iff y).mp b
  exact periodic_unique pa pb ha hb agree

/-- If a wave is reached after t steps the initial least period is
5 times a power of two, and every lower power is visited by time t. -/
theorem wave_descent (h : Wave (evol x t)) :
    ∃ k : Nat, k ≤ t ∧ Least x (5*2^k) ∧
      ∀ j, j ≤ k → ∃ s, s ≤ t ∧ Least (evol x s) (5*2^j) :=
  least_descent (by decide) (wave_five h).1

/-- The same test may be made on the smallest ring representing x. -/
theorem wave_basin_least_iff (x : Row) :
    (∃ t, Wave (evol x t)) ↔
      ∃ k : Nat, Least x (5*2^k) ∧ Wave (evol x (2^(5*2^k))) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,a,_⟩ := wave_descent h
    exact ⟨k,a,(wave_ring_iff a.1 a.2.1).mp ⟨t,h⟩⟩
  rintro ⟨_,_,h⟩
  exact ⟨_,h⟩

/-- A periodic row with a single black per five sites enters the wave
on the next tick. Its deep ancestors must escape every fixed period. -/
theorem wave_every_power (k : Nat) :
    ∃ x : Row, Least x (5*2^k) ∧ ∃ t, Wave (evol x t) := by
  let y : Row := fun i => decide (i%5=0)
  have off : ¬ Wave y := by
    rintro ⟨s,a⟩
    have b := a (-s)
    have c := a (1-s)
    rw [Bool.eq_iff_iff] at b c
    simp only [y,decide_eq_true_eq] at b c
    omega
  have on : Wave (evol y 1) := by
    refine ⟨1,fun i => ?_⟩
    simp only [evol,Rule30Jen.rule,y]
    apply Bool.eq_iff_iff.mpr
    simp
    rw [Bool.eq_iff_iff]
    simp
    omega
  have nonreturn (n : Nat) (pos : 0<n) : evol y n ≠ y := by
    intro eq
    exact off (eq ▸ wave_later on pos)
  obtain ⟨x,l,t,g⟩ := via_transient (by decide : 1<5) (wave_five on).1
    (z:=y) (u:=1) rfl nonreturn k
  exact ⟨x,l,t,g.symm ▸ on⟩

theorem wave_spectrum (p : Nat) :
    (∃ x : Row, Least x p ∧ ∃ t, Wave (evol x t)) ↔ ∃ k : Nat, p=5*2^k := by
  constructor
  · rintro ⟨x,a,t,h⟩
    obtain ⟨k,_,b,_⟩ := wave_descent h
    exact ⟨k,Nat.le_antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)⟩
  rintro ⟨k,rfl⟩
  exact wave_every_power k

/-- Exactly the initial least periods of rows supporting a permanently
active triple from some date. Every exponent occurs. -/
theorem active_spectrum (p : Nat) :
    (∃ x : Row, Least x p ∧ ∃ s j, ∀ n, Band (evol x) s j n) ↔ ∃ k : Nat, p=5*2^k := by
  simp only [active_iff (law_evol _)]
  exact wave_spectrum p

/-- Test for existence of a permanent triple without prescribing its site or start date. -/
theorem active_ring_iff (x : Row) :
    (∃ s j, ∀ n, Band (evol x) s j n) ↔
      ∃ k : Nat, Least x (5*2^k) ∧ Wave (evol x (2^(5*2^k))) :=
  (active_iff (law_evol x)).trans (wave_basin_least_iff x)

theorem active_unique (a : ∃ s j, ∀ n, Band (evol x) s j n)
    (b : ∃ s j, ∀ n, Band (evol y) s j n) (agree : Agrees x y r) : x=y :=
  wave_unique ((active_iff (law_evol x)).mp a) ((active_iff (law_evol y)).mp b) agree

/-- No eastern completion of this same western half has any column
that settles, even when the site and date are unrestricted. -/
theorem active_excludes_settling (a : ∃ s j, ∀ n, Band (evol x) s j n)
    (agree : Agrees x y r) : ¬ Rule30Settling.HasConstant y := by
  obtain ⟨k,least,wave⟩ := (active_ring_iff x).mp a
  intro settles
  rcases (Rule30Settling.has_iff y).mp settles with ⟨s,h⟩|d
  · have stripe := Rule30Settling.Agrees.striped (x:=y) (y:=x) (r:=r)
      (fun i l => (agree i l).symm) h
    obtain ⟨b,hb⟩ := stripe
    let z := fun i => Rule30MultiStrainHealing.altZ (i+s)
    have q : Period z 2 := by
      intro i
      unfold z Rule30MultiStrainHealing.altZ
      rw [show (i+(↑(2:Nat):Int)+s)%2 = (i+s)%2 by omega]
    have eq := periodic_unique (r:=b) least.1 (by decide : 0<2) least.2.1 q hb
    have := least.2.2 2 (by decide) (eq.symm ▸ q)
    have := Nat.two_pow_pos k
    omega
  have ring : ∃ p, Rule30Settling.Ring y p := by
    rcases (Rule30Settling.dies_iff y).mp d with u|⟨_,u⟩ <;> exact ⟨_,u⟩
  obtain ⟨p,g⟩ := ring
  have eq := periodic_unique least.1 g.1 least.2.1 g.2.1 agree
  subst y
  obtain ⟨t,ht⟩ := d
  let u := 2^(5*2^k)+t
  obtain ⟨i,j,m⟩ := (wave_five (wave_later wave (u:=u) (by unfold u;omega))).2
  have white := Rule30Settling.white_from ht (s:=u) (Nat.le_add_left _ _)
  exact m ((white i).trans (white j).symm)

end Ruliology.CellularAutomata.Rule30EventWords

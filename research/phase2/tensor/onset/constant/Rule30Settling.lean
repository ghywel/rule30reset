module
public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry

/-!
# Which initial rows admit a column that settles?

Fix the initial row through any site, and vary all sites to its east.
Either all completions settle at every site with the same checkerboard
phase, exactly one settles and dies on a finite ring, or no completion
has a column that settles. Each site has its own settling time.

We use the kit's alternating preimage synchronization, checkerboard
invasion, white pair expansion, periodic right preimages and depth cap.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30AlternatingPreimageSync (alternate black_tail_sync white_tail_sync)
open Rule30FiniteConfigs (shiftConfig evol_shiftConfig)
open Rule30PeriodicPreimageDepth (modulo_read shift_int depth_cap_global black_then_white)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)
open Rule30VacuumGapAncestry (Uniform white_pair_run_forces_gap white_pair_episode_has_black_slab)

abbrev Row := Int → Bool

def Settles (x : Row) (j : Int) (b : Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → evol x t j = b

def HasConstant (x : Row) : Prop := ∃ j b, Settles x j b

def Agrees (x y : Row) (r : Int) : Prop := ∀ i, i ≤ r → x i = y i

def Striped (x : Row) (k : Int) : Prop :=
  ∃ r, ∀ i, i ≤ r → x i = altZ (i+k)

def Dies (x : Row) : Prop := ∃ T, ∀ i, evol x T i = false

/-- One initial period and a bounded test of that ring. -/
def Ring (x : Row) (p : Nat) : Prop :=
  0 < p ∧ Period x p ∧
    ∀ i : Int, 0 ≤ i → i < p → evol x (2^p-1) i = false

variable {x y : Row} {k r : Int} {p : Nat}

theorem white_from {t : Nat} (a : ∀ i, evol x t i = false) {s : Nat}
    (l : t ≤ s) (j : Int) : evol x s j = false := by
  have g : evol x t = fun _ => false := funext a
  rw [show s=t+(s-t) by omega, ←evol_restart,g]
  exact Rule30PeriodicPreimageDepth.whites_forever _ _

/-- Before first extinction a nonwhite configuration has an all-black date. -/
theorem last_black (h : Dies x) (a : ¬∀ i, x i = false) :
    ∃ t, ∀ i, evol x t i = true := by
  obtain ⟨t,d⟩ := h
  induction t with
  | zero => exact (a d).elim
  | succ t ih =>
    by_cases b : ∀ i, evol x t i = false
    · exact ih b
    obtain ⟨i,e⟩ := Classical.not_forall.mp b
    refine ⟨t,fun j => ?_⟩
    have slab := white_pair_episode_has_black_slab x i t ((i-j).toNat+(j-i).toNat)
      (fun u => e (u i (by omega) (by omega)))
      (fun s _ l _ _ => white_from d (by omega : t+1 ≤ t+1+s) l)
    exact slab _ (by omega) (by omega)

theorem ring_iff (pos : 0<p) (per : Period x p) : Ring x p ↔ Dies x := by
  constructor
  · rintro ⟨_,_,w⟩
    refine ⟨2^p-1,fun i => ?_⟩
    have a : Period (evol x (2^p-1)) p := evol_shift_all per _
    rw [modulo_read a i]
    exact w _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
  intro d
  refine ⟨pos,per,?_⟩
  by_cases a : ∀ i, x i = false
  · exact fun i _ _ => white_from (x:=x) (t:=0) a (by omega) i
  obtain ⟨t,h⟩ := last_black d a
  have cap := depth_cap_global pos per h
  intro i _ _
  rw [show 2^p-1=t+(2^p-1-t) by omega]
  exact black_then_white h _ (by omega) _

/-- The only periods needed for nonconstant extinction are 3 times a power of two. -/
theorem dies_iff (x : Row) :
    Dies x ↔ Ring x 1 ∨ ∃ n, Ring x (3*2^n) := by
  constructor
  · intro d
    by_cases a : ∀ i, x i = false
    · exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (a _).trans (a i).symm)).mpr d)
    obtain ⟨t,h⟩ := last_black d a
    cases t with
    | zero =>
      have b : ∀ i, x i = true := h
      exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (b _).trans (b i).symm)).mpr d)
    | succ n =>
      have per : Period x (3*2^n) := fun i =>
        Rule30PeriodicRightPreimage.black_image_ancestry (x:=x) n i
          (fun j _ => h j) i (by omega)
      exact Or.inr ⟨n,(ring_iff (by have := Nat.two_pow_pos n;omega) per).mpr d⟩
  rintro (h|⟨_,h⟩) <;> exact (ring_iff h.1 h.2.1).mp h

/-- Two spatially periodic rows cannot first separate to the east of a cut. -/
theorem periodic_unique {q : Nat} (a : 0<p) (b : 0<q)
    (px : Period x p) (py : Period y q) (same : Agrees x y r) : x = y := by
  funext i
  let m := ((i-r).toNat : Int)
  have u : i + (-m*q)*p ≤ r := by
    have z : 0 ≤ m := by unfold m;omega
    have v := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (q:Int)) z
    have w := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (p:Int)) (show 0 ≤ m*q by omega)
    rw [Int.neg_mul,Int.neg_mul]
    simp only [Int.mul_one] at v w
    unfold m at *
    omega
  rw [←shift_int px (-m*q) i, same _ u, Int.mul_right_comm (-m), shift_int py]

theorem dies_unique (dx : Dies x) (dy : Dies y) (same : Agrees x y r) : x = y := by
  rcases (dies_iff x).mp dx with a|⟨_,a⟩ <;> rcases (dies_iff y).mp dy with b|⟨_,b⟩ <;>
    exact periodic_unique a.1 b.1 a.2.1 b.2.1 same

/-- A common deadline at each chosen site, uniform over changing the east. -/
theorem uniform_site (x : Row) (k a : Int) (h : ∀ i, i ≤ a → x i = altZ (i+k))
    (j : Int) :
    ∃ T, ∀ y, Agrees x y a → ∀ t, T ≤ t → evol y t j = altZ (j+k) := by
  let m := (a+k+1)/2
  let n := ((j+k)/2+1-m).toNat
  refine ⟨9*n,?_⟩
  intro y hy t lt
  have u (i : Int) (l : i<2*m) : shiftConfig y (-k) i = altZ i := by
    have b : i + -k ≤ a := by unfold m at l;omega
    rw [shiftConfig,←hy _ b,h _ b,show i + -k + k=i by omega]
  have g := evol_altZ_shield_and_two_ninths_invasion.2 m _ u n t lt (j+k)
    (by unfold n; omega)
  rwa [evol_shiftConfig,show j+k+ -k=j by omega] at g

theorem striped_site (h : Striped x k) (j : Int) : Settles x j (altZ (j+k)) := by
  obtain ⟨r,a⟩ := h
  obtain ⟨t,b⟩ := uniform_site x k r a j
  exact ⟨t,b x (fun _ _ => rfl)⟩

private theorem at_zero {b : Bool} (h : Settles x 0 b) :
    Striped x b.toNat ∨ (b = false ∧ Dies x) := by
  obtain ⟨t,a⟩ := h
  have tail (d : Nat) (g : ∀ m : Nat, d ≤ m → x (-(m:Int)) = alternate b m) :
      Striped x b.toNat := by
    refine ⟨-(d:Int),fun i l => ?_⟩
    have v := g (-i).toNat (by omega)
    rw [show -((-i).toNat:Int)=i by omega] at v
    rw [v]
    have o : (-i).toNat%2 = 0 ∨ (-i).toNat%2 = 1 := by omega
    rcases o with u|u <;> cases b <;> simp [alternate,u,altZ] <;> omega
  cases b with
  | true =>
    left
    exact tail (4*t) (fun m l => black_tail_sync x t (m+1) m
      (fun s b _ => a s b) l (by omega))
  | false =>
    by_cases latch : ∃ s, t ≤ s ∧ evol x s 1 = true
    · obtain ⟨s,l,e⟩ := latch
      left
      exact tail (4*s) (fun m b => white_tail_sync x s (m+1) m
        (fun i c _ => a i (by omega)) e b (by omega))
    right
    refine ⟨rfl,t,fun j => ?_⟩
    have gap := white_pair_run_forces_gap x 0 t (j.toNat+(-j).toNat)
    apply gap _ j (by omega) (by omega)
    intro s _ i l r
    rcases (show i=0 ∨ i=1 by omega) with u|u <;> subst i
    · exact a _ (by omega)
    exact Bool.eq_false_iff.mpr (fun z => latch ⟨_,by omega,z⟩)

/-- Eventual constancy from the initial checkerboard phase or a bounded ring test. -/
theorem initial_iff (x : Row) (j : Int) (b : Bool) :
    Settles x j b ↔ (∃ k : Int, Striped x k ∧ altZ (j+k) = b) ∨
      (b = false ∧ (Ring x 1 ∨ ∃ n, Ring x (3*2^n))) := by
  constructor
  · rintro ⟨t,h⟩
    have atj : Settles (shiftConfig x j) 0 b := by
      refine ⟨t,fun s l => ?_⟩
      rw [evol_shiftConfig,Int.zero_add,h s l]
    rcases at_zero atj with ⟨r,v⟩|⟨e,u,d⟩
    · left
      refine ⟨(b.toNat:Int)-j,⟨r+j,fun i l => ?_⟩,?_⟩
      · have f := v (i-j) (by omega)
        rwa [shiftConfig,Int.sub_add_cancel,show i-j+b.toNat=i+(b.toNat-j) by omega] at f
      rw [show j+((b.toNat:Int)-j)=b.toNat by omega]
      cases b <;> decide
    right
    refine ⟨e,(dies_iff x).mp ⟨u,fun i => ?_⟩⟩
    have f := d (i-j)
    rwa [evol_shiftConfig,Int.sub_add_cancel] at f
  rintro (⟨k,h,rfl⟩|⟨rfl,w⟩)
  · exact striped_site h j
  obtain ⟨t,z⟩ := (dies_iff x).mpr w
  exact ⟨t,fun _ l => white_from z l j⟩

theorem has_iff (x : Row) : HasConstant x ↔ (∃ k, Striped x k) ∨ Dies x := by
  constructor
  · rintro ⟨j,b,h⟩
    rcases (initial_iff x j b).mp h with ⟨k,a,_⟩|⟨_,v⟩
    · exact Or.inl ⟨k,a⟩
    exact Or.inr ((dies_iff x).mpr v)
  rintro (⟨k,a⟩|w)
  · exact ⟨0,_,striped_site a 0⟩
  exact ⟨0,false,(initial_iff x _ _).mpr (Or.inr ⟨rfl,(dies_iff x).mp w⟩)⟩

theorem Agrees.striped (a : Agrees x y r) (h : Striped x k) : Striped y k := by
  obtain ⟨s,b⟩ := h
  exact ⟨min r s, fun i l => (a _ (by omega)).symm.trans (b _ (by omega))⟩

theorem striped_not_dies (h : Striped x k) : ¬ Dies x := by
  rintro ⟨t,d⟩
  obtain ⟨s,c⟩ := striped_site h (1-k)
  have w := c (s+t) (by omega)
  rw [white_from d (by omega : t ≤ s+t),show 1-k+k=1 by omega] at w
  contradiction

/-- Any two different eastern continuations, possibly settling different sites
at different times, already certify the checkerboard alternative. -/
theorem two_easts_iff (x : Row) (r : Int) :
    (∃ y z, Agrees x y r ∧ Agrees x z r ∧ y ≠ z ∧ HasConstant y ∧ HasConstant z) ↔
    ∃ k, Striped x k := by
  constructor
  · rintro ⟨y,z,a,b,e,u,v⟩
    rcases (has_iff y).mp u with ⟨k,h⟩|dy
    · exact ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) h⟩
    rcases (has_iff z).mp v with ⟨k,h⟩|dz
    · exact ⟨k,Agrees.striped (x:=z) (r:=r) (fun i l => (b i l).symm) h⟩
    exact (e (dies_unique (r:=r) dy dz (fun i l => (a i l).symm.trans (b i l)))).elim
  rintro ⟨k,h⟩
  let z : Row := fun i => if i=r+1 then !x i else x i
  have b : Agrees x z r := fun i l => by simp [z,show i ≠ r+1 by omega]
  refine ⟨x,z,fun _ _ => rfl,b,?_,⟨0,_,striped_site h 0⟩,⟨0,_,striped_site (b.striped h) 0⟩⟩
  intro e
  have g := congrFun e (r+1)
  simp [z] at g

theorem unique_completion (d : Dies x) (a : Agrees x y r) :
    HasConstant y ↔ y = x := by
  constructor
  · intro h
    rcases (has_iff y).mp h with ⟨k,s⟩|b
    · have f : Striped x k := Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) s
      exact (striped_not_dies f d).elim
    exact (dies_unique d b a).symm
  rintro rfl
  exact (has_iff y).mpr (Or.inr d)

/-- Given the fixed sites through r, there are all, one or no eastern
completions with even one eventually constant column. In the first case
each site has a common deadline over all completions. -/
theorem completions (x : Row) (r : Int) :
    (∃ k, Striped x k ∧ ∀ j : Int, ∃ T, ∀ y, Agrees x y r →
        ∀ t, T ≤ t → evol y t j = altZ (j+k)) ∨
    (∃ y p, Agrees x y r ∧ Ring y p ∧ ∀ z, Agrees x z r → (HasConstant z ↔ z=y)) ∨
    (∀ y, Agrees x y r → ¬HasConstant y) := by
  by_cases s : ∃ k, Striped x k
  · obtain ⟨k,a,g⟩ := s
    left
    refine ⟨k,⟨a,g⟩,fun j => ?_⟩
    obtain ⟨T,l⟩ := uniform_site x k (min a r) (fun i e => g i (by omega)) j
    exact ⟨T,fun y b => l y (fun i e => b i (by omega))⟩
  right
  by_cases w : ∃ y, Agrees x y r ∧ Dies y
  · obtain ⟨y,b,d⟩ := w
    have rr : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,h⟩ := rr
    exact Or.inl ⟨y,p,b,h,fun z c =>
      unique_completion (r:=r) d (fun i l => (b i l).symm.trans (c i l))⟩
  right
  intro y a h
  rcases (has_iff y).mp h with ⟨k,v⟩|u
  · exact s ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) v⟩
  exact w ⟨y,a,u⟩

/-- Births and deaths are unbounded at every site as soon as one
column fails to settle. The bit b is the colour before the change. -/
theorem changes (h : ¬ HasConstant x) (j : Int) (b : Bool) (T : Nat) :
    ∃ t, T ≤ t ∧ evol x t j = b ∧ evol x (t+1) j = !b := by
  have often (c : Bool) : ∃ t, T ≤ t ∧ evol x t j = c := by
    apply Classical.byContradiction
    intro n
    apply h
    refine ⟨j,!c,T,fun t l => ?_⟩
    have e : evol x t j ≠ c := fun v => n ⟨t,l,v⟩
    cases c <;> simp_all
  obtain ⟨u,l,e⟩ := often b
  apply Classical.byContradiction
  intro n
  apply h
  refine ⟨j,b,u,?_⟩
  intro t a
  induction t with
  | zero => rwa [show 0=u by omega]
  | succ t ih =>
    by_cases h : u ≤ t
    · have z : evol x (t+1) j ≠ !b := fun v => n ⟨t,by omega,ih h,v⟩
      cases b <;> simp_all
    rwa [show t+1=u by omega]

end Ruliology.CellularAutomata.Rule30Settling

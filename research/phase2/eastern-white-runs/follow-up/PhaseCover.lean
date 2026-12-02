import EasternRuns

/-! A finite eastern observation that rules out a fall at the named column.
Here EasternRuns is S41 packet b, the version for any Rule 30 history. -/
namespace EasternPhaseCover

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30CenterRuns Rule30Realization
open EasternRuns

/-- The measurements are at sites i+1 and i+2 only, at times t through t+2. -/
def Mark (x : Int → Bool) (i : Int) (t : Nat) : Prop :=
  Run x t (i+1) 3 false ∨
    (evol x t (i+2)=false ∧ evol x t (i+1)=evol x (t+1) (i+1))

/-- Every arithmetic progression with this positive step meets a mark, even
when we discard an arbitrary initial segment by advancing its starting time. -/
def Covers (x : Int → Bool) (i : Int) (p : Nat) : Prop :=
  ∀ t : Nat, ∃ k : Nat, Mark x i (t+k*p)

/-- Equivalent residue formulation with an explicit cutoff. -/
theorem covers_iff_residues {x : Int → Bool} {i : Int} {p : Nat} (hp : 0<p) :
    Covers x i p ↔ ∀ r, r<p → ∀ T, ∃ t, T≤t ∧ t%p=r ∧ Mark x i t := by
  constructor
  · intro cover r hr T
    obtain ⟨k,h⟩ := cover (r+T*p)
    refine ⟨r+T*p+k*p,?_,?_,h⟩
    · have le := Nat.le_mul_of_pos_right T hp
      omega
    · simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  · intro visit t
    obtain ⟨v,le,modEq,h⟩ := visit (t%p) (Nat.mod_lt t hp) t
    have quot : t/p≤v/p := Nat.div_le_div_right le
    have dt := Nat.mod_add_div t p
    have dv := Nat.mod_add_div v p
    rw [Nat.mul_comm p (t/p)] at dt
    rw [Nat.mul_comm p (v/p)] at dv
    refine ⟨v/p-t/p,?_⟩
    rw [Nat.sub_mul,show t+(v/p*p-t/p*p)=v by omega]
    exact h

/-- Just triples of whites at the first eastern site already suffice when
their starting times hit every late residue. -/
theorem covers_of_white_triples {x : Int → Bool} {i : Int} {p : Nat} (hp : 0<p)
    (h : ∀ r, r<p → ∀ T, ∃ t, T≤t ∧ t%p=r ∧ Run x t (i+1) 3 false) : Covers x i p := by
  apply (covers_iff_residues hp).mpr
  intro r hr T
  obtain ⟨t,late,phase,w⟩ := h r hr T
  exact ⟨t,late,phase,Or.inl w⟩

/-- Odd western depths of a white run can certify any inner no-fall edge
which fits inside the determined triangle, including one read from a moving site. -/
theorem odd_white_forbids_fall {x : Int → Bool} {m : Int} {a L k u : Nat}
    (w : Run x a m L false) (odd : k%2=1) (fits : u+1+k<L) :
    evol x (a+u) (m-(k:Int))=true → evol x (a+u+1) (m-(k:Int))=true := by
  obtain ⟨l,h⟩ := west_of_white x a L m w
  intro on
  rw [h k u (by omega)] at on
  rw [Nat.add_assoc,h k (u+1) fits]
  have prev := preRow_eq_true on
  exact decide_eq_true ⟨by omega,Or.inl odd⟩

/-- A period-p candidate has no fall on any phase marked after its onset. -/
theorem mark_forbids_fall {x : Int → Bool} {i : Int} {t : Nat} (h : Mark x i t) :
    evol x t i=true → evol x (t+1) i=true := by
  rcases h with w | ⟨white,same⟩
  · simpa only [Nat.add_zero,Int.natCast_one,show i+1-1=i by omega] using
      odd_white_forbids_fall (u:=0) (k:=1) w (by decide) (by decide)
  · have back := evol_left x t (i+1)
    rw [show i+1-1=i by omega,show i+1+1=i+2 by omega,white,←same] at back
    cases eq : evol x t (i+1) <;> simp [eq] at back <;> simp [back]

/-- Three consecutive whites at i+2 need agree with the tested phase only
once in one of two visits: on a white interval the nearer site can rise once. -/
private theorem one_of_two {x : Int → Bool} {a L u v : Nat} {i : Int}
    (w : Run x a (i+2) L false) (uv : u<v) (fits : v+2<L) :
    Mark x i (a+u) ∨ Mark x i (a+v) := by
  obtain ⟨l,profile⟩ := west_of_white x a L (i+2) w
  have near (n : Nat) (hn : n+1<L) :
      evol x (a+n) (i+1) = decide (l≤n) := by
    have h := profile 1 n hn
    rw [show i+2-(1:Nat)=i+1 by omega] at h
    rw [h]; unfold preRow; congr 1; apply propext; omega
  by_cases eq : evol x (a+u) (i+1)=evol x (a+u+1) (i+1)
  · exact Or.inl (Or.inr ⟨w u (by omega),eq⟩)
  · right; right
    refine ⟨w v (by omega),?_⟩
    rw [Nat.add_assoc,near u (by omega),near (u+1) (by omega)] at eq
    rw [Nat.add_assoc,near v (by omega),near (v+1) (by omega)]
    by_cases e : l≤u+1
    · rw [decide_eq_true (by omega : l≤v),decide_eq_true (by omega : l≤v+1)]
    · simp [show ¬l≤u by omega,e] at eq

/-- S41 implies coverage with a fixed two-column, three-tick sensor. -/
theorem covers_of_eastern {x : Int → Bool} (h : Eastern x) (i : Int) (p : Nat) (hp : 0<p) :
    Covers x i p := by
  have pair := (eastern_iff_pair x (i+1)).mp h
  intro t
  let N := t+2*p+3
  have align (a : Nat) : ∃ k u : Nat, t+k*p=a+u ∧ u+p+2<N := by
    have d := Nat.mod_add_div a p
    rw [Nat.mul_comm p (a/p)] at d
    have rem := Nat.mod_lt a hp
    refine ⟨a/p+1,t+p-a%p,?_⟩
    rw [Nat.add_mul,Nat.one_mul]
    dsimp [N]
    omega
  rcases pair with first | second
  · obtain ⟨a,w⟩ := first N
    obtain ⟨k,u,eq,hu⟩ := align a
    refine ⟨k,Or.inl ?_⟩
    intro v hv
    rw [eq,Nat.add_assoc]
    exact w (u+v) (by omega)
  · obtain ⟨a,w⟩ := second N
    rw [show i+1+1=i+2 by omega] at w
    obtain ⟨k,u,eq,hu⟩ := align a
    rcases one_of_two w (by omega : u<u+p) hu with m | m
    · exact ⟨k,eq ▸ m⟩
    · refine ⟨k+1,?_⟩
      rwa [Nat.add_mul,Nat.one_mul,←Nat.add_assoc,eq,Nat.add_assoc]

/-- For any history, coverage of a given period makes a periodic column
eventually constant. The hypothesis is specific to that one period. -/
theorem constant_of_cover {x : Int → Bool} {i : Int} {T p : Nat}
    (c : Covers x i p) (per : ∀ t, T≤t → evol x (t+p) i=evol x t i) :
    ∃ A b, ∀ t, A≤t → evol x t i=b := by
  apply eventually_const_of_mono (T:=T)
  intro t ht on
  obtain ⟨k,m⟩ := c t
  have atFirst := periodic_mul (f:=fun s => evol x s i) per k t ht
  have atSecond := periodic_mul (f:=fun s => evol x s i) per k (t+1) (by omega)
  have h := mark_forbids_fall m (atFirst.trans on)
  rw [show t+k*p+1=t+1+k*p by omega] at h
  exact atSecond.symm.trans h

theorem excludes_period {i : Int} {T p : Nat} (c : Covers seed i p) :
    ¬ (∀ t, T≤t → cell (t+p) i=cell t i) := by
  intro h
  apply no_column_eventually_constant i
  simpa only [evol_seed] using constant_of_cover (T:=T) c (by simpa only [evol_seed] using h)

private theorem same_phase {f : Nat → Bool} {T p t s : Nat}
    (per : ∀ a, T≤a → f (a+p)=f a) (ht : T≤t) (hs : T≤s) (phase : t%p=s%p) : f t=f s := by
  have a := periodic_mul per (s/p) t ht
  have b := periodic_mul per (t/p) s hs
  have dt := Nat.mod_add_div t p
  have ds := Nat.mod_add_div s p
  rw [Nat.mul_comm p (t/p)] at dt
  rw [Nat.mul_comm p (s/p)] at ds
  rw [show t+s/p*p=s+t/p*p by omega] at a
  exact a.symm.trans b

/-- One observed no-fall edge per phase excludes the candidate, whatever
sensor certifies those edges. -/
theorem excludes_candidate_of_no_falls {i : Int} {T p : Nat} (hp : 0<p)
    (w : ∀ r, r<p → ∃ t, T≤t ∧ t%p=r ∧ (cell t i=true → cell (t+1) i=true)) :
    ¬ (∀ t, T≤t → cell (t+p) i=cell t i) := by
  intro per
  apply no_column_eventually_constant i
  apply eventually_const_of_mono (T:=T)
  intro t ht b
  obtain ⟨s,hs,sr,noFall⟩ := w (t%p) (Nat.mod_lt _ hp)
  have eq := same_phase (f:=fun v => cell v i) per hs ht sr
  have nxt := same_phase (f:=fun v => cell v i) per (t:=s+1) (s:=t+1) (by omega) (by omega)
    (by rw [Nat.add_mod s 1 p,Nat.add_mod t 1 p,sr])
  exact nxt.symm ▸ noFall (eq.trans b)

/-- For a specified onset and period, one observed eastern mark in each
phase after that onset already excludes the candidate for the singleton. -/
theorem excludes_candidate {i : Int} {T p : Nat} (hp : 0<p)
    (w : ∀ r, r<p → ∃ t, T≤t ∧ t%p=r ∧ Mark seed i t) :
    ¬ (∀ t, T≤t → cell (t+p) i=cell t i) := by
  apply excludes_candidate_of_no_falls hp
  intro r hr
  obtain ⟨t,late,phase,m⟩ := w r hr
  exact ⟨t,late,phase,by simpa only [evol_seed] using mark_forbids_fall m⟩

/-- With equality witnesses one phase may be omitted. All other edges
of the cyclic phase word form a connected path. -/
theorem excludes_candidate_of_equalities {i : Int} {T p r : Nat} (hr : r<p)
    (w : ∀ q, q<p → q≠r → ∃ t, T≤t ∧ t%p=q ∧ cell t i=cell (t+1) i) :
    ¬ (∀ t, T≤t → cell (t+p) i=cell t i) := by
  intro per
  let s := r+T*p
  have sl : T≤s := by
    have := Nat.le_mul_of_pos_right T (by omega : 0<p)
    dsimp [s]; omega
  have sr : s%p=r := by simp only [s,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  have stays (t : Nat) (lt : T≤t) (diff : cell t i≠cell s i) : cell (t+1) i=cell t i := by
    have phases : t%p≠r := by
      intro phase
      exact diff (same_phase (f:=fun v => cell v i) per lt sl (phase.trans sr.symm))
    obtain ⟨v,vl,pv,eq⟩ := w (t%p) (Nat.mod_lt _ (by omega)) phases
    have first := same_phase (f:=fun j => cell j i) per vl lt pv
    have next := same_phase (f:=fun j => cell j i) per (t:=v+1) (s:=t+1) (by omega) (by omega)
      (by rw [Nat.add_mod v 1 p,Nat.add_mod t 1 p,pv])
    exact next.symm.trans (eq.symm.trans first)
  apply no_column_eventually_constant i
  by_cases changes : ∃ t, T≤t ∧ cell t i≠cell s i
  · obtain ⟨t,late,diff⟩ := changes
    have tail : ∀ k : Nat, cell (t+k) i=cell t i := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact (stays (t+k) (by omega) (ih ▸ diff)).trans ih
    exact ⟨t,cell t i,fun v hv => by simpa only [show t+(v-t)=v by omega] using tail (v-t)⟩
  · refine ⟨T,cell s i,fun t lt => ?_⟩
    exact Classical.byContradiction fun d => changes ⟨t,lt,d⟩

theorem problem1_of_covers (h : ∀ p : Nat, 0<p → Covers seed 0 p) : Problem1 := by
  rintro ⟨T,p,hp,per⟩
  exact excludes_period (T:=T) (h p hp) per

end EasternPhaseCover

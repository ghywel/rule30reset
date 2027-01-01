module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-! When two columns of a rule 30 history repeat. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoColumns
open Rule30Jen Rule30Realization Rule30SuperluminalWaves

/-- Column `i` of the history of `y` repeats from some tick on. -/
def Repeats (y : Int → Bool) (i : Int) : Prop := EventuallyPeriodic fun t => evol y t i

/-- Two different columns of the history of `y` repeat, each with its own period. -/
def TwoRepeat (y : Int → Bool) : Prop := ∃ i j, i ≠ j ∧ Repeats y i ∧ Repeats y j

variable {y e : Int → Bool}

theorem left_cell (t : Nat) (i : Int) :
    evol y t (i-1) = xor (evol y (t+1) i) (evol y t i || evol y t (i+1)) :=
  Rule30FiniteConfigs.evol_left y t i

/-- Two repeating columns give a whole half-line of columns with one period and one onset. -/
theorem TwoRepeat.half (h : TwoRepeat y) : ∃ c T P, 0 < P ∧
    ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t+P) i = evol y t i := by
  have main {i j : Int} (lt : i < j) (a : Repeats y i) (b : Repeats y j) : ∃ c T P, 0 < P ∧
      ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t+P) i = evol y t i := by
    have n : Repeats y (i+1) := by
      by_cases e : j = i+1
      · rwa [← e]
      · exact Rule30FiniteConfigs.between_periodic (by omega) a b
    obtain ⟨T,P,pos,u,v⟩ := common_period a n
    refine ⟨i,T,P,pos,fun k hk => ?_⟩
    have := (Rule30FiniteConfigs.periodic_left_all u v (i-k).toNat).1
    rwa [show i-((i-k).toNat:Int) = k by omega] at this
  obtain ⟨i,j,ne,a,b⟩ := h
  rcases Int.lt_or_gt_of_ne ne with lt|lt
  · exact main lt a b
  · exact main lt b a

/-- If two columns repeat, then every column west of a repeating one repeats. -/
theorem TwoRepeat.west (h : TwoRepeat y) {j : Int} (hj : Repeats y j) : ∀ i, i ≤ j → Repeats y i := by
  obtain ⟨c,T,P,pos,per⟩ := h.half
  have base : ∀ i, i ≤ c → Repeats y i := fun i hi => ⟨T,P,pos,per i hi⟩
  have up : ∀ n : Nat, c+n ≤ j → Repeats y (c+n) := by
    intro n
    induction n with
    | zero => intro _; exact base _ (by omega)
    | succ n ih =>
      intro hn
      by_cases e : c+((n+1:Nat):Int) = j
      · rwa [e]
      · have := Rule30FiniteConfigs.between_periodic (j := c+n) (k := j) (by omega) (ih (by omega)) hj
        rwa [show c+((n+1:Nat):Int) = c+n+1 by omega]
  intro i hi
  by_cases le : i ≤ c
  · exact base i le
  · have := up (i-c).toNat (by omega)
    rwa [show c+((i-c).toNat:Int) = i by omega] at this

/-- **The repeating columns of a history** are none, a single one, all up to some column, or all. -/
theorem repeating_columns (y : Int → Bool) : (∀ i, ¬ Repeats y i) ∨ (∃ c, ∀ i, Repeats y i ↔ i = c) ∨
    (∃ c, ∀ i, Repeats y i ↔ i ≤ c) ∨ ∀ i, Repeats y i := by
  by_cases none : ∀ i, ¬ Repeats y i
  · exact Or.inl none
  obtain ⟨c,hc⟩ := Classical.not_forall_not.mp none
  by_cases two : TwoRepeat y
  · by_cases all : ∀ i, Repeats y i
    · exact Or.inr (Or.inr (Or.inr all))
    obtain ⟨m,hm⟩ := Classical.not_forall.mp all
    have last : ∀ n : Nat, ¬ Repeats y (c+n) → ∃ k, ∀ i, Repeats y i ↔ i ≤ k := by
      intro n
      induction n with
      | zero => intro h; exact absurd (by simpa using hc) h
      | succ n ih =>
        intro h
        by_cases q : Repeats y (c+n)
        · refine ⟨c+n,fun i => ⟨fun r => ?_,fun le => two.west q i le⟩⟩
          apply Classical.byContradiction
          intro lt
          exact h (two.west r _ (by omega))
        · exact ih q
    have gt : c < m := by
      apply Classical.byContradiction
      intro le
      exact hm (two.west hc m (by omega))
    exact Or.inr (Or.inr (Or.inl (last (m-c).toNat (by rwa [show c+((m-c).toNat:Int) = m by omega]))))
  · refine Or.inr (Or.inl ⟨c,fun i => ⟨fun r => ?_,fun e => e ▸ hc⟩⟩)
    exact Classical.byContradiction fun ne => two ⟨i,c,ne,r,hc⟩

/-- Histories equal on two neighbouring columns from some tick on are equal on all columns west of them. -/
private theorem same_west {s n : Int} {T : Nat}
    (a : ∀ t, T ≤ t → evol y t s = evol y t (s-n)) (b : ∀ t, T ≤ t → evol y t (s-1) = evol y t (s-n-1))
    (k : Nat) : ∀ t, T ≤ t → evol y t (s-k) = evol y t (s-k-n) ∧
      evol y t (s-k-1) = evol y t (s-k-n-1) := by
  induction k with
  | zero => intro t ht; simpa using ⟨a t ht,b t ht⟩
  | succ k ih =>
    intro t ht
    have u := ih t ht
    have v := ih (t+1) (by omega)
    rw [show s-((k+1:Nat):Int) = s-k-1 by omega,show s-k-1-n = s-k-n-1 by omega]
    refine ⟨u.2,?_⟩
    rw [left_cell t (s-k-1),left_cell t (s-k-n-1),v.2,u.2,
      show s-k-1+1 = s-(k:Int) by omega,show s-k-n-1+1 = s-k-n by omega,u.1]

/-- A half-line of repeating columns repeats in space as well. -/
theorem half_space {c : Int} {T P : Nat} (pos : 0 < P)
    (h : ∀ i, i ≤ c → ∀ t, T ≤ t → evol y (t+P) i = evol y t i) :
    ∃ d n : Nat, 0 < n ∧ ∀ i, i ≤ c-d → ∀ t, T ≤ t → evol y t (i-n) = evol y t i := by
  let word (m : Nat) : List Bool :=
    (List.range (2*P)).map fun r : Nat => evol y (T+r/2) (c-m-((r%2:Nat):Int))
  obtain ⟨m,n,lt,_,e⟩ := pigeonhole (2*P) word (by intro m; simp [word])
  have read (r : Nat) (hr : r < 2*P) :
      evol y (T+r/2) (c-m-((r%2:Nat):Int)) = evol y (T+r/2) (c-n-((r%2:Nat):Int)) := by
    have := congrArg (fun l => l.getD r false) e
    simpa [word,List.getD_eq_getElem?_getD,hr] using this
  have cell (s : Nat) (hs : s < P) :
      evol y (T+s) (c-m) = evol y (T+s) (c-n) ∧ evol y (T+s) (c-m-1) = evol y (T+s) (c-n-1) := by
    have a := read (2*s) (by omega)
    have b := read (2*s+1) (by omega)
    rw [show 2*s/2 = s by omega,show 2*s%2 = 0 by omega] at a
    rw [show (2*s+1)/2 = s by omega,show (2*s+1)%2 = 1 by omega] at b
    exact ⟨by simpa using a,by simpa using b⟩
  have all (t : Nat) (ht : T ≤ t) :
      evol y t (c-m) = evol y t (c-n) ∧ evol y t (c-m-1) = evol y t (c-n-1) := by
    have r := cell ((t-T)%P) (Nat.mod_lt _ pos)
    have w : t = T+(t-T)%P + (t-T)/P*P := by
      have := Nat.mod_add_div (t-T) P
      rw [Nat.mul_comm] at this; omega
    have move (i : Int) (hi : i ≤ c) : evol y t i = evol y (T+(t-T)%P) i := by
      conv => lhs; rw [w]
      exact periodic_mul (f := fun t => evol y t i) (h i hi) _ _ (by omega)
    rw [move _ (by omega),move _ (by omega),move _ (by omega),move _ (by omega)]
    exact r
  refine ⟨m,n-m,by omega,fun i hi t ht => ?_⟩
  have := (same_west (y := y) (s := c-m) (n := ((n-m:Nat):Int)) (T := T)
    (fun t ht => by rw [show c-(m:Int)-((n-m:Nat):Int) = c-n by omega]; exact (all t ht).1)
    (fun t ht => by rw [show c-(m:Int)-((n-m:Nat):Int) = c-n by omega]; exact (all t ht).2)
    (c-m-i).toNat t ht).1
  rw [show c-(m:Int)-((c-m-i).toNat:Int) = i by omega] at this
  exact this.symm

private theorem many {c : Int} {n T : Nat} (h : ∀ i, i ≤ c → ∀ t, T ≤ t → evol y t (i-n) = evol y t i)
    (k : Nat) : ∀ i, i ≤ c → ∀ t, T ≤ t → evol y t (i-k*n) = evol y t i := by
  have pos : ∀ k : Nat, (0:Int) ≤ k*n := fun k => by exact_mod_cast Nat.zero_le (k*n)
  induction k with
  | zero => intro i _ t _; simp
  | succ k ih =>
    intro i hi t ht
    have := pos k
    rw [show i-((k+1:Nat):Int)*n = i-k*n-n by rw [Int.natCast_succ,Int.add_mul,Int.one_mul]; omega,
      h _ (by omega) t ht,ih i hi t ht]

/-- The rows of a spatially periodic row repeat in time. -/
theorem periodic_in_time (h : SpatiallyPeriodic e) :
    ∃ T P, 0 < P ∧ ∀ t, T ≤ t → evol e (t+P) = evol e t := by
  obtain ⟨n,pos,per⟩ := h
  obtain ⟨a,b,lt,_,eq⟩ := pigeonhole n (fun t => (List.range n).map fun r : Nat => evol e t r) (by intro; simp)
  have same : evol e b = evol e a := by
    funext i
    have cell (r : Nat) (hr : r < n) : evol e a r = evol e b r := by
      have := congrArg (fun l => l.getD r false) eq
      simpa [List.getD_eq_getElem?_getD,hr] using this
    have at0 (t : Nat) : evol e t i = evol e t ((i%n).toNat:Int) := by
      have m := Int.emod_nonneg i (show (n:Int) ≠ 0 by omega)
      rw [Int.toNat_of_nonneg m]
      have k := Int.emod_add_mul_ediv i n
      by_cases q : 0 ≤ i/n
      · have := evol_periodic per (i/n).toNat t (i%n)
        rw [Int.toNat_of_nonneg q,Int.mul_comm,k] at this
        exact this
      · have := evol_periodic per (-(i/n)).toNat t i
        rw [Int.toNat_of_nonneg (by omega),Int.neg_mul,Int.mul_comm] at this
        rw [← this]; congr 1; omega
    have lt' : (i%n).toNat < n := by
      have := Int.emod_lt_of_pos i (show (0:Int) < n by omega)
      omega
    rw [at0 b,at0 a,cell _ lt']
  refine ⟨a,b-a,by omega,fun t ht => ?_⟩
  rw [show t+(b-a) = b+(t-a) by omega,← Rule30FiniteRoots.evol_add,same,Rule30FiniteRoots.evol_add,
    show a+(t-a) = t by omega]

/-- **Two columns of a history repeat exactly when a whole half-line of it becomes the history of a
spatially periodic row.** -/
theorem two_repeat_iff : TwoRepeat y ↔ ∃ (e : Int → Bool) (c : Int) (S : Nat), SpatiallyPeriodic e ∧
    ∀ t i, i ≤ c → evol y (S+t) i = evol e t i := by
  constructor
  · intro h
    obtain ⟨c0,T,P,pos,per⟩ := h.half
    obtain ⟨d,n,hn,space⟩ := half_space pos per
    obtain ⟨c,hc⟩ : ∃ c, c = c0-d := ⟨_,rfl⟩
    rw [← hc] at space
    have nz : (n:Int) ≠ 0 := by omega
    let e : Int → Bool := fun i => evol y T (c-(c-i)%n)
    have pe : ∀ i, e (i+n) = e i := by
      intro i
      show evol y T (c-(c-(i+n))%n) = evol y T (c-(c-i)%n)
      rw [show c-(i+n) = c-i+(-1)*n by omega,Int.add_mul_emod_self_right]
    have agree : ∀ i, i ≤ c → e i = evol y T i := by
      intro i hi
      have q : 0 ≤ (c-i)/n := Int.ediv_nonneg (by omega) (by omega)
      have m := Int.emod_nonneg (c-i) nz
      have k := Int.emod_add_mul_ediv (c-i) n
      have := many space ((c-i)/n).toNat (c-(c-i)%n) (by omega) T (Nat.le_refl _)
      rw [Int.toNat_of_nonneg q,Int.mul_comm] at this
      show evol y T (c-(c-i)%n) = _
      rw [← this]; congr 1; omega
    refine ⟨e,c,T,⟨n,hn,pe⟩,fun t i hi => ?_⟩
    have far : i-((t:Nat):Int)*n+t ≤ c := by
      have : (t:Int) ≤ t*n := by exact_mod_cast Nat.le_mul_of_pos_right t hn
      omega
    have a := evol_periodic pe t t (i-t*n)
    rw [show i-(t:Int)*n+t*n = i by omega] at a
    have b := Rule30ZeroBoundaryBarriers.evol_local_le (x := evol y T) (x' := e) (d := 0) (b := c)
      (fun p hp => by rw [Int.add_zero]; exact agree p hp) t (i-t*n) far
    rw [Int.add_zero,Rule30FiniteRoots.evol_add] at b
    rw [a,b,many space t i hi _ (by omega)]
  · rintro ⟨e,c,S,he,h⟩
    obtain ⟨T,P,pos,per⟩ := periodic_in_time he
    have one (i : Int) (hi : i ≤ c) : Repeats y i := by
      refine ⟨S+T,P,pos,fun t ht => ?_⟩
      show evol y (t+P) i = evol y t i
      rw [show t+P = S+(t-S+P) by omega,h _ i hi,per _ (by omega),← h _ i hi,
        show S+(t-S) = t by omega]
    exact ⟨c,c-1,by omega,one c (by omega),one _ (by omega)⟩

/-- Spatially periodic rows that agree on a half-line are equal. -/
private theorem equal_of_west {f : Int → Bool} (he : SpatiallyPeriodic e) (hf : SpatiallyPeriodic f)
    {c : Int} (h : ∀ i, i ≤ c → e i = f i) : e = f := by
  obtain ⟨n,hn,pe⟩ := he
  obtain ⟨m,hm,pf⟩ := hf
  funext i
  let k := (i-c).toNat
  have big : (k:Int) ≤ k*(m*n) := by
    exact_mod_cast Nat.le_mul_of_pos_right k (Nat.mul_pos hm hn)
  have a := periodic_add_mul pe (k*m) (i-k*(m*n))
  have b := periodic_add_mul pf (k*n) (i-k*(m*n))
  have ea : ((k*m:Nat):Int)*n = k*(m*n) := by push_cast; rw [Int.mul_assoc]
  have eb : ((k*n:Nat):Int)*m = k*(m*n) := by push_cast; rw [Int.mul_assoc,Int.mul_comm (n:Int) m]
  rw [ea,Int.sub_add_cancel] at a
  rw [eb,Int.sub_add_cancel] at b
  rw [a,b,h _ (by unfold k at *; omega)]

private theorem periodic_later (he : SpatiallyPeriodic e) (S : Nat) : SpatiallyPeriodic (evol e S) := by
  obtain ⟨n,hn,pe⟩ := he
  exact ⟨n,hn,fun i => by simpa using evol_periodic pe 1 S i⟩

/-- **A disturbed background.** Let a row be a spatially periodic row `e` far to the west. Two columns of its history
repeat exactly when, from some tick on, a whole half-line of it is the history of `e`. -/
theorem background_iff (he : SpatiallyPeriodic e) {b : Int} (west : ∀ i, i < b → y i = e i) :
    TwoRepeat y ↔ ∃ (c : Int) (S : Nat), ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  rw [two_repeat_iff]
  constructor
  · rintro ⟨f,c,S,hf,h⟩
    have far : ∀ i, i ≤ b-1-S → evol y S i = evol e S i := by
      intro i hi
      have := Rule30ZeroBoundaryBarriers.evol_local_le (x := e) (x' := y) (d := 0) (b := b-1)
        (fun p hp => by rw [Int.add_zero]; exact west p (by omega)) S i (by omega)
      rwa [Int.add_zero] at this
    have eq : f = evol e S := by
      refine equal_of_west hf (periodic_later he S) (c := min c (b-1-S)) fun i hi => ?_
      rw [← far i (by omega)]
      exact (h 0 i (by omega)).symm
    refine ⟨c,S,fun t ht i hi => ?_⟩
    rw [show t = S+(t-S) by omega,h _ i hi,eq,Rule30FiniteRoots.evol_add]
  · rintro ⟨c,S,h⟩
    refine ⟨evol e S,c,S,periodic_later he S,fun t i hi => ?_⟩
    rw [h _ (by omega) i hi,Rule30FiniteRoots.evol_add]

end Ruliology.CellularAutomata.Rule30TwoColumns

module
public import Ruliology.CellularAutomata.Rule30EdgeLocation

/-!
# Sharp detection of departures from a family of periodic records

A reference record is read on its absolute clock. When d observations
identify any reference, a lag discrepancy forces w-d consecutive rejected
starts at width w. A shortest break reveals the whole discrepancy mask.
Every ambiguity of length d-1 constructs such a break on a free stream.
The moving left edge supplies a discrepancy for the single seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CalendarBreaks

variable {α : Type} {D : (Nat → α) → Prop} {x f g : Nat → α} {p d w k u v : Nat}

def Cyclic (D : (Nat → α) → Prop) (p : Nat) : Prop :=
  ∀ f, D f → ∀ i, f (i+p) = f i

def Reads (x f : Nat → α) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → x i = f i

def Identifies (D : (Nat → α) → Prop) (d : Nat) : Prop :=
  ∀ f g, D f → D g → ∀ a, Reads f g a d → f = g

def Hit (D : (Nat → α) → Prop) (x : Nat → α) (w a : Nat) : Prop :=
  ∃ f, D f ∧ Reads x f a w

def Misses (D : (Nat → α) → Prop) (x : Nat → α) (w a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → ¬ Hit D x w i

/-- Neighbouring successes agree on their whole reference if the overlap suffices. -/
theorem join (key : Identifies D d) (df : D f) (dg : D g)
    (left : Reads x f u w) (right : Reads x g v w)
    (ord : u ≤ v) (room : v+d ≤ u+w) : f = g :=
  key f g df dg v fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))

/-- A change between two references excludes every intervening start
which overlaps both given windows by at least d letters. -/
theorem between (key : Identifies D d) (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g v w)
    (short : v+d ≤ u+w+1) : ∀ i, u < i → i < v → ¬ Hit D x w i := by
  rintro i lo hi ⟨h,dh,hit⟩
  exact diff ((join key df dh left hit (by omega) (by omega)).trans
    (join key dh dg hit right (by omega) (by omega)))

private theorem lastHit (D : (Nat → α) → Prop) (x : Nat → α) (w k : Nat)
    (some : ∃ j, j ≤ k ∧ Hit D x w j) :
    ∃ j, j ≤ k ∧ Hit D x w j ∧ ∀ t, j < t → t ≤ k → ¬ Hit D x w t := by
  induction k with
  | zero =>
    obtain ⟨j,l,h⟩ := some
    exact ⟨j,l,h,by intros; omega⟩
  | succ k ih =>
    by_cases e : Hit D x w (k+1)
    · exact ⟨k+1,by omega,e,by intros; omega⟩
    obtain ⟨i,h,g⟩ := some
    have ne : i ≠ k+1 := fun eq => e (eq ▸ g)
    obtain ⟨j,l,a,b⟩ := ih ⟨i,by omega,g⟩
    exact ⟨j,by omega,a,fun t lo hi ok =>
      b t lo (by have : t ≠ k+1 := fun eq => e (eq ▸ ok); omega) ok⟩

/-- A slip forces w-d failed starts. Their first start is close enough
to the slip to locate the two flanking windows in the equality case. -/
theorem detect (cyc : Cyclic D p) (key : Identifies D d) (dp : d ≤ p)
    (pw : p ≤ w) (early : w-d ≤ k+1) (slip : x k ≠ x (k+p)) :
    ∃ s, k+1 ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d) := by
  by_cases h : ∃ i, k+1 ≤ i+(w-d) ∧ i ≤ k ∧ Hit D x w i
  · obtain ⟨i,lo,hi,ok⟩ := h
    obtain ⟨j,lj,⟨f,df,F⟩,last⟩ := lastHit D x w k ⟨i,hi,ok⟩
    have ij : i ≤ j := Nat.le_of_not_gt fun lt => last i lt hi ok
    have gap : j+w ≤ k+p := by
      apply Nat.le_of_not_gt
      intro ne
      apply slip
      rw [F k lj (by omega), F (k+p) (by omega) (by omega), cyc f df]
    refine ⟨j+1,by omega,by omega,?_⟩
    intro t l r good
    by_cases htk : t ≤ k
    · exact last t (by omega) htk good
    obtain ⟨g,dg,G⟩ := good
    have eq := join key df dg F G (by omega) (by omega)
    apply slip
    rw [F k lj (by omega),G (k+p) (by omega) (by omega),← eq,cyc f df]
  · exact ⟨k+1-(w-d),by omega,by omega,fun i l r ok => h ⟨i,by omega,by omega,ok⟩⟩

/-- A shortest switch starts at u, with the next hit at u+w-d+1.
The mask specifies all internal comparisons, including both ends. -/
structure Switch (D : (Nat → α) → Prop) (x : Nat → α) (p d w u : Nat) : Prop where
  rejected : Misses D x w (u+1) (w-d)
  records : ∃ f g, D f ∧ D g ∧ f ≠ g ∧ Reads x f u w ∧ Reads x g (u+w-d+1) w ∧
    Reads f g (u+w-d+1) (d-1) ∧
    x (u+w-p) ≠ x (u+w) ∧ x (u+w-d) ≠ x (u+w-d+p) ∧
    ∀ t, u ≤ t → t+p < u+w-d+1+w →
      (x t ≠ x (t+p) ↔ u+w-p ≤ t ∧ t ≤ u+w-d ∧ f t ≠ g t)

theorem switch_of_hits (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pw : p ≤ w)
    (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g (u+w-d+1) w) :
    Switch D x p d w u := by
  have overlap : Reads f g (u+w-d+1) (d-1) := fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))
  have a : f (u+w) ≠ g (u+w) := by
    intro e
    apply diff
    apply key f g df dg (u+w-d+1)
    intro i lo hi
    by_cases l : i=u+w
    · exact l.symm ▸ e
    · exact overlap i lo (by omega)
  have b : f (u+w-d) ≠ g (u+w-d) := by
    intro e
    apply diff
    apply key f g df dg (u+w-d)
    intro i lo hi
    by_cases l : i=u+w-d
    · exact l.symm ▸ e
    · exact overlap i (by omega) (by omega)
  refine ⟨fun t lo hi => between key df dg diff left right (by omega) t (by omega) (by omega),
    f,g,df,dg,diff,left,right,overlap,?_,?_,?_⟩
  · rw [left _ (by omega) (by omega), right _ (by omega) (by omega)]
    have eq := cyc f df (u+w-p)
    rw [Nat.sub_add_cancel (by omega : p ≤ u+w)] at eq
    rwa [← eq]
  · rw [left _ (by omega) (by omega),right _ (by omega) (by omega),cyc g dg]
    exact b
  · intro i lo hi
    by_cases l : i+p < u+w
    · rw [left i lo (by omega),left _ (by omega) l,cyc f df]
      simp [show ¬ u+w-p ≤ i by omega]
    by_cases r : u+w-d+1 ≤ i
    · rw [right i r (by omega),right _ (by omega) hi,cyc g dg]
      simp [show ¬ i ≤ u+w-d by omega]
    rw [left i lo (by omega),right _ (by omega) hi,cyc g dg]
    simp [show u+w-p ≤ i by omega,show i ≤ u+w-d by omega]

/-- Either the run extends or its full transition is determined by a pair
of distinct calendars with exactly d-1 shared letters at the join. -/
theorem alternative (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (early : w-d ≤ k) (slip : x k ≠ x (k+p)) :
    (∃ s, k ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d+1)) ∨
    ∃ u, u+w-p ≤ k ∧ k ≤ u+w-d ∧ Switch D x p d w u := by
  obtain ⟨s,l,r,bad⟩ := detect cyc key dp pw (by omega) slip
  by_cases left : Hit D x w (s-1)
  · by_cases right : Hit D x w (s+(w-d))
    · obtain ⟨f,df,F⟩ := left
      obtain ⟨g,dg,G⟩ := right
      rw [show s+(w-d) = s-1+w-d+1 by omega] at G
      refine Or.inr ⟨s-1,by omega,by omega,
        switch_of_hits cyc key pos dp pw df dg ?_ F G⟩
      intro e
      apply slip
      rw [F _ (by omega) (by omega),G (k+p) (by omega) (by omega),← e,cyc f df]
    · exact Or.inl ⟨s,by omega,r,fun i a b h => by
        by_cases eq : i=s+(w-d)
        · exact right (eq ▸ h)
        · exact bad i a (by omega) h⟩
  · exact Or.inl ⟨s-1,by omega,by omega,fun i a b h => by
      by_cases eq : i=s-1
      · exact left (eq ▸ h)
      · exact bad i (by omega) (by omega) h⟩

/-- Shortest switches survive shrinking both windows toward the common seam. -/
theorem trim {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (sw : Switch D x p d w u) : Switch D x p d b (u+w-b) := by
  obtain ⟨f,g,df,dg,ne,F,G,_⟩ := sw.records
  apply switch_of_hits cyc key pos dp pb df dg ne
  · exact fun i lo hi => F i (by omega) (by omega)
  · exact fun i lo hi => G i (by omega) (by omega)

/-- One exclusion at a fixed width improves every wider test.
Only switches whose discrepancy interval covers k need be excluded. -/
theorem longer {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (early : w-d ≤ k) (slip : x k ≠ x (k+p))
    (no : ∀ v, v+b-p ≤ k → k ≤ v+b-d → ¬ Switch D x p d b v) :
    ∃ s, k ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d+1) := by
  rcases alternative cyc key pos dp (by omega : p ≤ w) early slip with h | ⟨u,l,r,sw⟩
  · exact h
  · exact (no (u+w-b) (by omega) (by omega) (trim cyc key pos dp pb bw sw)).elim

private theorem shift (cyc : Cyclic D p) (df : D f) (i n : Nat) :
    f (i+n*p) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,cyc f df,ih]

/-- Any unequal pair with an ambiguous overlap of length d-1 gives a real
stream with precisely w-d failures in total, at any requested minimum age. -/
theorem realize (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (df : D f) (dg : D g) (diff : f ≠ g)
    {b : Nat} (agree : Reads f g b (d-1)) (age : Nat) :
    ∃ (y : Nat → α) (j : Nat), age ≤ j ∧ Switch D y p d w j ∧
      (∀ t, y t = if t < j+w then f t else g t) ∧
      (∀ t, ¬ Hit D y w t ↔ j < t ∧ t ≤ j+w-d) ∧
      ∀ t, y t ≠ y (t+p) ↔ j+w-p ≤ t ∧ t ≤ j+w-d ∧ f t ≠ g t := by
  let n := age+w+1
  have big : age+w+1 ≤ n*p := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ p by omega)
    rw [Nat.mul_one] at h
    exact h
  let j := b+n*p-(w-d+1)
  have lj : age ≤ j := by unfold j; omega
  have start : j+w-d+1 = b+n*p := by unfold j; omega
  let y := fun t => if t < j+w then f t else g t
  have left : ∀ i, i < j+w → y i = f i := fun i h => ite_eq_left h
  have right (i : Nat) (hi : j+w-d+1 ≤ i) : y i = g i := by
    by_cases lt : i < j+w
    · rw [left _ lt]
      have a := agree (i-n*p) (by omega) (by omega)
      have s := shift cyc df (i-n*p) n
      have t := shift cyc dg (i-n*p) n
      rw [Nat.sub_add_cancel (by omega : n*p ≤ i)] at s t
      exact s.trans (a.trans t.symm)
    · exact ite_eq_right lt
  have sw := switch_of_hits (x:=y) (u:=j) cyc key pos dp pw df dg diff
    (fun i _ hi => left i hi) (fun i lo _ => right i lo)
  refine ⟨y,j,lj,sw,fun _ => rfl,?_,?_⟩
  · intro t
    constructor
    · intro bad
      by_cases l : t ≤ j
      · exact (bad ⟨f,df,fun i _ hi => left i (by omega)⟩).elim
      by_cases r : t ≤ j+w-d
      · exact ⟨by omega,r⟩
      · exact (bad ⟨g,dg,fun i lo _ => right i (by omega)⟩).elim
    · rintro ⟨l,r⟩
      exact sw.rejected t (by omega) (by omega)
  · intro t
    by_cases l : t+p < j+w
    · rw [left t (by omega),left _ l,cyc f df]
      simp [show ¬ j+w-p ≤ t by omega]
    by_cases r : j+w-d+1 ≤ t
    · rw [right t r,right _ (by omega),cyc g dg]
      simp [show ¬ t ≤ j+w-d by omega]
    rw [left _ (by omega),right _ (by omega),cyc g dg]
    simp [show j+w-p ≤ t by omega, show t ≤ j+w-d by omega]

/-- If d is the least recognition length, no positive improvement of the
failure count is possible, even when early discrepancies are ignored. -/
theorem sharp (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (prev : ¬ Identifies D (d-1)) (age : Nat) :
    ∃ (y : Nat → α) (k : Nat), age ≤ k ∧ y k ≠ y (k+p) ∧
      (∃ s, Misses D y w s (w-d)) ∧ ∀ s, ¬ Misses D y w s (w-d+1) := by
  apply Classical.byContradiction
  intro no
  apply prev
  intro f g df dg b agree
  apply Classical.byContradiction
  intro diff
  obtain ⟨y,j,l,sw,_,bad,_⟩ := realize cyc key pos dp pw df dg diff agree age
  obtain ⟨_,_,_,_,_,_,_,_,first,_⟩ := sw.records
  refine no ⟨y,j+w-p,by omega,by rwa [Nat.sub_add_cancel (by omega : p ≤ j+w)],⟨j+1,sw.rejected⟩,?_⟩
  intro s h
  have a := (bad s).mp (h s (by omega) (by omega))
  have z := (bad (s+(w-d))).mp (h _ (by omega) (by omega))
  omega

open Rule30EdgeLocation

/-- The same discrepancy works simultaneously for every dictionary and
every window width for which the requested lookback is available. -/
theorem observed_detect {a K P S : Nat} (cert : Settled K P S)
    (hp : 0 < P) (lag : 0 < p) (width : K ≤ a+p) (age : S ≤ a+p) :
    ∃ k, a ≤ k ∧ k+K+1 ≤ 2*a+p+2*P ∧ observed k ≠ observed (k+p) ∧
      ∀ (C : (Nat → Bool × Bool) → Prop) (r n : Nat),
        Cyclic C p → Identifies C r → r ≤ p → p ≤ n → n-r ≤ a+1 →
        ∃ s, k+1 ≤ s+(n-r) ∧ s+n ≤ k+p+1 ∧ Misses C observed n s (n-r) := by
  have ex : ∃ i, i < a+p+2*P-K ∧ observed (a+i) ≠ observed (a+i+p) := by
    apply Classical.byContradiction
    intro no
    have rep : ∀ i < a+p+2*P-K, observed (a+p+i) = observed (a+i) := by
      intro i hi
      rw [show a+p+i=a+i+p by omega]
      exact Eq.symm (Classical.byContradiction fun e => no ⟨i,hi,e⟩)
    have lim := repeat_bound hp width cert age (by omega : a < a+p) rep
    omega
  obtain ⟨i,l,ne⟩ := ex
  exact ⟨a+i,by omega,by omega,ne,fun _ _ _ c h r w m => detect c h r w (by omega) ne⟩

/-- With no assumption on the single seed, w-d consecutive failures occur
after every date a. Only the centre and its white-time neighbour are read. -/
theorem observed_run {C : (Nat → Bool × Bool) → Prop} (cyc : Cyclic C p)
    (key : Identifies C d) (lag : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) (a : Nat) :
    ∃ s, a ≤ s ∧ s+d ≤ 2*a+(w-d)+2*p ∧ Misses C observed w s (w-d) := by
  obtain ⟨k,lo,hi,_,all⟩ := observed_detect (a:=a+(w-d)-1)
    (of_return (K:=0) (P:=1) (T:=0) (by decide)) (by decide) lag (by omega) (by omega)
  obtain ⟨s,l,r,bad⟩ := all C d w cyc key dp pw (by omega)
  exact ⟨s,by omega,by omega,bad⟩

end Ruliology.CellularAutomata.Rule30CalendarBreaks

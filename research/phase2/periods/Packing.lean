module
public import Aligned

/-!
# One fewer lag than the number of possible histories

Any K selected clock offsets, not K+1, contain a difference admitting
arbitrarily late complementary diagonals, provided there are at most K
western histories of the desired positive length per relevant phase.
For windows of at least p ticks one may choose any single starting phase.
The first disagreement supplies two translated copies of the offsets with
the same K−1 initial colours but different final colours.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ReversalPacking
open Rule30Jen Rule30Entry

def Match (x y w : Nat) := ∀ j < w, cell (x+j) (-1) = cell (y+j) (-1)

/-- At most K histories of length w on each relevant phase of the clock.
Restricting the base date to T modulo d gives all phases for d=1 and just
one chosen phase for d=p. -/
def Cap (T p w K : Nat) (d : Nat := 1) := ∀ S ≥ T, d ∣ S-T → ∀ a : Nat → Nat, ∃ i j,
  i < j ∧ j ≤ K ∧ Match (S+a i*p) (S+a j*p) w

/-- This bound ignores all restrictions on the western neighbour. -/
theorem binaryCap (T p w : Nat) : Cap T p w (2^w) := by
  intro S _ _ a
  let f := fun i => (List.range w).map (fun j => cell (S+a i*p+j) (-1))
  obtain ⟨i,j,l,u,e⟩ := pigeonhole w f (by intro i; simp [f])
  refine ⟨i,j,l,u,fun k hk => ?_⟩
  exact List.map_inj_left.mp e k (List.mem_range.mpr hk)

private theorem first (x y n : Nat) (e : ¬ Match x y n) :
    ∃ i < n, Match x y i ∧ cell (x+i) (-1) ≠ cell (y+i) (-1) := by
  induction n with
  | zero => exact (e (fun _ h => (Nat.not_lt_zero _ h).elim)).elim
  | succ n ih =>
    by_cases t : Match x y n
    · refine ⟨n,by omega,t,fun d => e (fun j hj => ?_)⟩
      by_cases g : j=n
      · rwa [g]
      exact t j (by omega)
    obtain ⟨i,hi,h,w⟩ := ih t
    exact ⟨i,by omega,h,w⟩

private theorem centers {T p S : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hs : T ≤ S) (m n i : Nat) : cell (S+m*p+i) 0 = cell (S+n*p+i) 0 := by
  have f (k : Nat) : cell (S+k*p+i) 0 = cell (S+i) 0 := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f := fun t => cell t 0) per k _ (by omega)
  exact (f m).trans (f n).symm

/-- Only white dates need to be counted. On a black date the next centre
bit already determines the western bit. -/
theorem maskedCap {T p w W d : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (count : ∀ S ≥ T, d ∣ S-T → (delayedPrefix S (w+1)).length ≤ W) :
    Cap T p w (2^W) d := by
  intro S hs mul a
  let f (k : Nat) := (delayedPrefix S (w+1)).map (fun i => cell (S+a k*p+i) (-1))
  obtain ⟨m,n,lt,le,e⟩ := pigeonhole (delayedPrefix S (w+1)).length f
    (by intro k; simp [f])
  refine ⟨m,n,lt,Nat.le_trans le (Nat.pow_le_pow_right (by omega) (count S hs mul)),?_⟩
  intro i hi
  have fixed (k : Nat) : cell (S+a k*p+i) 0 = cell (S+i) 0 := by
    simpa using centers per hs (a k) 0 i
  cases c : cell (S+i) 0 with
  | false =>
    exact List.map_inj_left.mp e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [c]⟩)
  | true =>
    change cell (S+a m*p+i) (0-1) = cell (S+a n*p+i) (0-1)
    rw [cell_left _ 0,cell_left _ 0,(fixed m).trans c,(fixed n).trans c,Bool.true_or,Bool.true_or,
      Nat.add_assoc (S+a m*p),Nat.add_assoc (S+a n*p),centers per hs _ (a n) (i+1)]

/-- For one selected starting phase it suffices to count the white dates
of a single window. -/
theorem onePhaseCap {T p w : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    Cap T p w (2^(delayedPrefix T (w+1)).length) p := by
  apply maskedCap per
  intro S hs mul
  have e (i : Nat) : cell (S+i) 0 = cell (T+i) 0 := by
    obtain ⟨k,hk⟩ := mul
    rw [Nat.mul_comm] at hk
    simpa [show T+k*p=S by omega] using centers per (S:=T) (by omega) k 0 i
  simp [delayedPrefix,e]

/-- A common shift by a multiple of d places the first differing bit in
the d positions starting at q. -/
private theorem fork {T p S d : Nat} (hp : 0 < p) (hd : 0 < d)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (q : Nat) :
    ∃ b ≥ S, d ∣ b-S ∧ ∃ m n i, m < n ∧ q ≤ i ∧ i < q+d ∧ b+n*p+i < 2*(S+2^q*p) ∧
      Match (b+m*p) (b+n*p) i ∧ cell (b+m*p+i) (-1) ≠ cell (b+n*p+i) (-1) := by
  obtain ⟨m,n,lt,le,e⟩ := binaryCap T p q S hs (Nat.one_dvd _) id
  change Match (S+m*p) (S+n*p) q at e
  have diff : ¬ Match (S+m*p) (S+n*p) (S+n*p) := by
    intro h
    have g := Nat.mul_lt_mul_of_pos_right lt hp
    obtain ⟨i,hi,lo,_⟩ := delayedWitness (S+m*p) (S+n*p) (S+n*p+1)
      (by omega) (fun j _ => centers per hs _ _ j) h
    omega
  obtain ⟨i,hi,h,j⟩ := first _ _ _ diff
  have big : q ≤ i := Nat.le_of_not_gt (fun t => j (e _ t))
  let z := d*((i-q)/d)
  have eq : (i-q)%d + z = i-q := Nat.mod_add_div _ _
  have lim := Nat.mod_lt (i-q) hd
  let b := S+z
  have bound := Nat.mul_le_mul_right p le
  refine ⟨b,by unfold b; omega,⟨(i-q)/d,by unfold b z; omega⟩,
    m,n,i-z,lt,by omega,by omega,by unfold b; omega,?_,?_⟩
  · intro k hk
    rw [show b+m*p+k=S+m*p+(z+k) by unfold b; omega,
      show b+n*p+k=S+n*p+(z+k) by unfold b; omega]
    exact h _ (by omega)
  · rwa [show b+m*p+(i-z)=S+m*p+i by unfold b; omega,
      show b+n*p+(i-z)=S+n*p+i by unfold b; omega]

/-- A collision among K chosen translates. The common shift may be a
multiple of d when d is at most both the period and the width. -/
theorem collision {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ C ≥ S, ∃ i j, i < j ∧ j ≤ L ∧
      C+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) ∧
      Match (C+a i*p) (C+a j*p) w := by
  let q := a L*p+(w-d)
  obtain ⟨b,hb,dv,m,n,v,mn,vlo,vhi,lim,same,last⟩ := fork hp hd per hs q
  have agree (i : Nat) (hi : i < L) :
      Match (b+m*p+a i*p) (b+n*p+a i*p) w := by
    have l := Nat.mul_le_mul_right p (inc i L hi (by omega))
    rw [Nat.succ_mul] at l
    intro s hs'
    rw [Nat.add_assoc,Nat.add_assoc (b+n*p)]
    exact same _ (by unfold q at vlo; omega)
  have bound (z j : Nat) (hz : z ≤ n) (hj : j ≤ L) :
      b+z*p+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) := by
    have l : a j ≤ a L := by
      rcases Nat.lt_or_eq_of_le hj with u|u
      · exact Nat.le_of_lt (inc j L u (by omega))
      exact Nat.le_of_eq (congrArg a u)
    have := Nat.mul_le_mul_right p l
    have := Nat.mul_le_mul_right p hz
    unfold q at lim vlo
    omega
  let f (i : Nat) := if i ≤ L then m+a i else n+a L
  have dv2 : d ∣ b-T := by
    rw [show b-T=b-S+(S-T) by omega]
    exact Nat.dvd_add dv mult
  obtain ⟨i,j,lt,le,e⟩ := cap b (by omega) dv2 f
  unfold f at e
  rw [ite_eq_left (show i ≤ L by omega),Nat.add_mul,← Nat.add_assoc] at e
  by_cases small : j ≤ L
  · rw [ite_eq_left small,Nat.add_mul,← Nat.add_assoc] at e
    exact ⟨b+m*p,by omega,i,j,lt,small,bound m j (by omega) small,e⟩
  rw [ite_eq_right small,Nat.add_mul,← Nat.add_assoc] at e
  by_cases eq : i = L
  · subst i
    apply False.elim
    apply last
    unfold q at vlo vhi
    rw [show v=a L*p+(v-a L*p) by omega,← Nat.add_assoc,← Nat.add_assoc]
    exact e (v-a L*p) (by omega)
  refine ⟨b+n*p,by omega,i,L,by omega,by omega,bound n L (by omega) (by omega),?_⟩
  intro k hk
  exact (agree i (by omega) k hk).symm.trans (e k hk)

/-- All observations lie after S and before a finite explicit deadline. -/
theorem selected {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ ∃ t ≥ S+w, t+(a j-a i)*p < 4*(S+2^(a L*p+(w-d))*p) ∧
      cell t 0 = false ∧ aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u) := by
  obtain ⟨C,hc,i,j,lt,le,lim,e⟩ := collision hp per hs mult hd dp hw cap a inc
  have pair := inc i j lt le
  have gap := Nat.mul_lt_mul_of_pos_right pair hp
  obtain ⟨k,b,d,z,flip,_⟩ := alignedWitness (C+a i*p) (C+a j*p) (w+1)
    (by omega) (fun s _ => centers per (S:=C) (by omega) _ _ s) e
  have eq : C+a i*p+k+(a j-a i)*p = C+a j*p+k := by
    have v : a i*p+(a j-a i)*p = a j*p := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt pair)]
    omega
  refine ⟨i,j,lt,le,C+a i*p+k,by omega,by omega,z,?_⟩
  rwa [eq]

/-- A finite union of bounded sets is bounded. -/
private theorem uniform {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ i ≤ k, ∃ N, ∀ t ≥ N, ¬ P i t) :
    ∃ N, ∀ i ≤ k, ∀ t ≥ N, ¬ P i t := by
  induction k with
  | zero =>
    obtain ⟨N,q⟩ := h 0 (by omega)
    exact ⟨N,fun i hi => by rwa [show i=0 by omega]⟩
  | succ k ih =>
    obtain ⟨M,m⟩ := ih (fun i hi => h _ (by omega))
    obtain ⟨N,n⟩ := h (k+1) (by omega)
    refine ⟨M+N,fun i hi t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact m i (by omega) _ (by omega)
    exact n _ (by omega)

def Good (D lag : Nat) := ∀ S : Nat, ∃ t ≥ S, cell t 0 = false ∧
    aligned D (t+lag) = (fun u => !aligned D t u)

/-- The selected pair is fixed once and works past every cutoff. -/
theorem everyDifferenceSet {T p w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ Good (w+1) ((a j-a i)*p) := by
  apply Classical.byContradiction
  intro no
  let X (i j t : Nat) := i < j ∧ cell t 0 = false ∧
    aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u)
  have cut (i j : Nat) (le : j ≤ L) : ∃ N, ∀ t ≥ N, ¬ X i j t := by
    apply Classical.byContradiction
    intro bad
    have often (S : Nat) : ∃ t ≥ S, X i j t := by
      apply Classical.byContradiction
      intro none
      exact bad ⟨S,fun t ht z => none ⟨t,ht,z⟩⟩
    obtain ⟨_,_,lt,_⟩ := often 0
    apply no
    refine ⟨i,j,lt,le,fun S => ?_⟩
    obtain ⟨t,ht,_,z⟩ := often S
    exact ⟨t,ht,z⟩
  have cut' (i : Nat) : ∃ N, ∀ t ≥ N, ¬ ∃ j ≤ L, X i j t := by
    obtain ⟨N,q⟩ := uniform (P:=X i) L (cut i)
    exact ⟨N,fun t ht ⟨j,le,z⟩ => q _ le t ht z⟩
  obtain ⟨N,q⟩ := uniform (P:=fun i t => ∃ j ≤ L, X i j t) L (fun i _ => cut' i)
  have high : N ≤ d*N := by simpa using Nat.mul_le_mul_right N hd
  have dv : d ∣ T+d*N-T := ⟨N, by omega⟩
  obtain ⟨i,j,lt,le,t,ht,_,z⟩ := selected hp per (S:=T+d*N) (by omega) dv hd dp hw cap a inc
  exact q i (by omega) t (by omega) ⟨j,le,lt,z⟩

/-- In particular, the multiplier is strictly below the alphabet size. -/
theorem shorter {T p w K d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (hK : 0 < K) (cap : Cap T p w K d) :
    ∃ h, 0 < h ∧ h < K ∧ Good (w+1) (h*p) := by
  obtain ⟨L,rfl⟩ : ∃ L, K=L+1 := ⟨K-1,by omega⟩
  obtain ⟨i,j,lt,le,g⟩ := everyDifferenceSet hp per hd dp hw cap id (fun i j l _ => l)
  exact ⟨j-i,by omega,by omega,g⟩

/-- If w covers at least one period, count white dates at any one chosen
phase. This includes a phase minimising the white count. -/
theorem shorterMasked {T p w : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hw : p ≤ w) :
    ∃ h, 0 < h ∧ h < 2^(delayedPrefix T (w+1)).length ∧ Good (w+1) (h*p) :=
  shorter hp per hp (Nat.le_refl _) hw (Nat.pow_pos (by omega)) (onePhaseCap per)

end Ruliology.CellularAutomata.Rule30ReversalPacking

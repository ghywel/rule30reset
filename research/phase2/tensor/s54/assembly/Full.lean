module

public import Ruliology.CellularAutomata.Rule30EdgeLocation
public import Ruliology.CellularAutomata.Rule30SeedLeftSide
public import Ruliology.CellularAutomata.Rule30GateTrapBranching

/-!
# Quiet stretches and compulsory changes beside a repeating 0111

Sample the cell at +1 on white dates. A change compares samples 28 apart.
The local eastern computations appear as explicit hypotheses QuietTest,
Tests and Ends. The finite deadlines, tight overlaps and the driven
four-change example use none of those hypotheses.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Quiet

/-! ## The two patterns and the finite list of exclusions -/

/-- A disagreement 28 samples apart: the phase slip of Condrey's bare-wall study. -/
def Slip (b : Nat → Bool) (t : Nat) : Prop := b t ≠ b (t+28)

/-- Condrey's five-hit word, black at 0, 3, 6, 16 and 18 modulo 28. -/
def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

def phase (p i : Nat) : Bool := if p = 28 then false else motif (p+i)

theorem period (p t : Nat) : phase p (t+28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

theorem white (t : Nat) : phase 28 t = false := by simp [phase]

def tally (f : Nat → Nat) (a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => tally f a n + f (a+n)

theorem slide (f : Nat → Nat) (a n : Nat) :
    tally f a n + f (a+n) = tally f (a+1) n + f a := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, tally, ih, show a+(n+1)=a+1+n by omega]
    omega

def dist (p q a : Nat) : Nat :=
  tally (fun k => if phase p k = phase q k then 0 else 1) a 28

theorem dist_shift (p q a : Nat) : dist p q (a+1) = dist p q a := by
  unfold dist
  apply Nat.add_right_cancel
  have h := slide (fun k => if phase p k = phase q k then 0 else 1) a 28
  rw [period, period] at h
  exact h.symm

theorem dist_zero (p q a : Nat) : dist p q a = dist p q 0 := by
  induction a with
  | zero => rfl
  | succ a h => rw [dist_shift, h]

set_option maxHeartbeats 1000000 in
private theorem distances28 : ∀ p q : Fin 29,
    (p.val = q.val → dist p q 0 = 0) ∧
    (p.val ≠ q.val → (p.val = 28 ∨ q.val = 28) → dist p q 0 = 5) ∧
    (p.val ≠ q.val → p.val < 28 → q.val < 28 → 6 ≤ dist p q 0 ∧ dist p q 0 % 2 = 0) := by
  decide +kernel

theorem distances {p q : Nat} (hp : p ≤ 28) (hq : q ≤ 28) (a : Nat) :
    (p = q → dist p q a = 0) ∧
    (p ≠ q → (p = 28 ∨ q = 28) → dist p q a = 5) ∧
    (p ≠ q → p < 28 → q < 28 → 6 ≤ dist p q a ∧ dist p q a % 2 = 0) := by
  rw [dist_zero]
  exact distances28 ⟨p,by omega⟩ ⟨q,by omega⟩

/-- The designated starts of the twenty other nonwhite rotation classes
from the width-20 graph. Each inner list gives the black offsets from zero. -/
def rejected : List (List Nat) :=
  [[0, 3],
   [0, 3, 14, 16],
   [0, 3, 13, 16],
   [0, 3, 13, 16, 18],
   [0, 3, 11, 14],
   [0, 3, 9, 12],
   [0, 3, 6],
   [15, 18, 21, 24],
   [0, 2],
   [0, 2, 14, 16],
   [0, 2, 12, 15],
   [0, 2, 12, 14],
   [0, 2, 12, 14, 16],
   [0, 2, 10, 13],
   [0, 2, 10, 13, 16],
   [0, 2, 10, 12],
   [0, 2, 10, 12, 14],
   [0, 2, 8, 11],
   [0, 2, 4],
   [0, 2, 4, 7]]

/-- A sample word in chronological order. -/
def window (b : Nat → Bool) (s : Nat) : List Bool :=
  (List.range 28).map (fun i => b (s+i))

/-- Finite rotation test. Only the first 28 bits of w are consulted.
The designation of the excluded phase matters for the 101-sample test. -/
def Sieve (L : List (List Bool)) : Prop :=
  ∀ w : Nat → Bool, (∀ r, r < 28 → window (fun i => w (i%28)) r ∈ L) →
    (∃ p, p ≤ 28 ∧ ∀ i, i < 28 → w i = phase p i) ∨
    (∃ x ∈ rejected, ∃ r, r < 28 ∧ ∀ i, i < 28 → w ((r+i)%28) = decide (i ∈ x))

/-- Two inputs from the eastern calculation. The 20-site language supplies L.
The longer tests retain common cells across consecutive four-tick blocks. -/
def QuietTest (b : Nat → Bool) (lo : Nat) : Prop :=
  (∃ L : List (List Bool), (∀ s, lo ≤ s → window b s ∈ L) ∧ Sieve L) ∧
    ∀ x ∈ rejected, ∀ s, lo ≤ s →
      ¬ (∀ i, i < 101 → b (s+i) = decide (i%28 ∈ x))

theorem repeat28 {b : Nat → Bool} {a : Nat}
    (quiet : ∀ t, a ≤ t → t < a+100 → ¬ Slip b t)
    (k : Nat) (hk : k < 128) : b (a+k) = b (a+k%28) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 28
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m,rfl⟩ : ∃ m, k = m+28 := ⟨k-28, by omega⟩
      have q : b (a+m) = b (a+m+28) :=
        Classical.byContradiction (quiet (a+m) (by omega) (by omega))
      rw [← Nat.add_assoc, ← q, Nat.add_mod_right]
      exact ih m (by omega) (by omega)

theorem on_calendar (p a : Nat) (hp : p ≤ 28) :
    ∃ q, q ≤ 28 ∧ ∀ i, phase p i = phase q (a+i) := by
  by_cases h : p = 28
  · exact ⟨28,by omega,by simp [h,white]⟩
  · let q := (p+28-a%28)%28
    have hq : q < 28 := Nat.mod_lt _ (by decide)
    refine ⟨q,by omega,?_⟩
    intro i
    have e : (p+i)%28 = (q+(a+i))%28 := by unfold q; omega
    simp only [phase,ite_eq_right h,ite_eq_right (Nat.ne_of_lt hq),motif,e]

theorem classify {b : Nat → Bool} {lo a : Nat} (test : QuietTest b lo) (start : lo ≤ a)
    (quiet : ∀ t, a ≤ t → t < a+100 → ¬ Slip b t) :
    ∃ p, p ≤ 28 ∧ ∀ t, a ≤ t → t < a+128 → b t = phase p t := by
  obtain ⟨⟨L,mem,sieve⟩,exclude⟩ := test
  let w := fun i => b (a+i)
  have all : ∀ r, r < 28 → window (fun i => w (i%28)) r ∈ L := by
    intro r hr
    have e : window (fun i => w (i%28)) r = window b (a+r) := by
      unfold window
      apply List.map_congr_left
      intro i hi
      have h := List.mem_range.mp hi
      rw [Nat.add_assoc]
      exact (repeat28 quiet (r+i) (by omega)).symm
    rw [e]
    exact mem (a+r) (by omega)
  rcases sieve w all with ⟨p,hp,h⟩ | ⟨x,hx,r,hr,h⟩
  · obtain ⟨q,hq,eq⟩ := on_calendar p a hp
    refine ⟨q,hq,?_⟩
    intro t lt ht
    obtain ⟨i,rfl⟩ : ∃ i, t = a+i := ⟨t-a,by omega⟩
    rw [repeat28 quiet i (by omega),←eq]
    have e : phase p (i%28) = phase p i := by
      simp only [phase, motif, Nat.add_mod_mod]
    exact (h (i%28) (by omega)).trans e
  · apply False.elim
    apply exclude x hx (a+r) (by omega)
    intro i hi
    rw [Nat.add_assoc, repeat28 quiet (r+i) (by omega)]
    have e : (r+i)%28 = (r+i%28)%28 := (Nat.add_mod_mod _ _ _).symm
    rw [e]
    exact h (i%28) (by omega)

/-! ## Recognising a phase and detecting a change -/

/-- An ordinary 28-sample window follows a template, on the absolute calendar. -/
def Good (b : Nat → Bool) (s : Nat) : Prop :=
  ∃ p, p ≤ 28 ∧ ∀ i, s ≤ i → i < s+28 → b i = phase p i

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- Thirteen consecutive samples can still be ambiguous. -/
theorem ambiguous : (5 : Nat) ≠ 17 ∧
    ∀ i : Fin 13, phase 5 i = phase 17 i := by decide +kernel

/-- The first fourteen bits suffice to recover both the type and phase. -/
theorem identify {p q : Nat} (hp : p ≤ 28) (hq : q ≤ 28) (a : Nat)
    (h : ∀ i, i < 14 → phase p (a+i) = phase q (a+i)) : p = q := by
  let slide := fun z => if z = 28 then 28 else (z+a)%28
  have bound (z) : slide z ≤ 28 := by unfold slide; split <;> omega
  have eval (z i) : phase (slide z) i = phase z (a+i) := by
    by_cases e : z=28
    · simp [slide,e,white]
    · simp only [slide, ite_eq_right e, phase,
        ite_eq_right (show (z+a)%28 ≠ 28 by omega), motif, Nat.mod_add_mod, Nat.add_assoc]
  have same : slide p = slide q := by
    have eq := phase14 ⟨slide p, by have := bound p; omega⟩
      ⟨slide q, by have := bound q; omega⟩ (by
        intro i
        change phase (slide p) i.val = phase (slide q) i.val
        rw [eval,eval]
        exact h i i.isLt)
    exact congrArg Fin.val eq
  unfold slide at same
  split at same <;> split at same <;> omega

/-- Short gaps between two successful window starts cannot hide a slip. -/
theorem bridge {b : Nat → Bool} {u v k : Nat}
    (left : Good b u) (right : Good b v)
    (uk : u ≤ k) (kv : k < v) (gap : v ≤ u+14) : ¬ Slip b k := by
  obtain ⟨p,hp,hl⟩ := left
  obtain ⟨q,hq,hr⟩ := right
  have eq : p=q := identify hp hq v fun i hi =>
    (hl (v+i) (by omega) (by omega)).symm.trans (hr (v+i) (by omega) (by omega))
  subst q
  intro bad
  apply bad
  rw [hl k uk (by omega), hr (k+28) (by omega) (by omega), period]

private theorem last_good (b : Nat → Bool) (k : Nat)
    (h : ∃ i, i ≤ k ∧ Good b i) :
    ∃ j, j ≤ k ∧ Good b j ∧ ∀ i, j < i → i ≤ k → ¬ Good b i := by
  induction k with
  | zero =>
    obtain ⟨i,hi,ok⟩ := h
    exact ⟨i,hi,ok,by intros; omega⟩
  | succ k ih =>
    by_cases now : Good b (k+1)
    · exact ⟨k+1,by omega,now,by intros; omega⟩
    have prev : ∀ i, i ≤ k+1 → Good b i → i ≤ k := by
      intro i hi ok
      by_cases eq : i = k+1
      · exact (now (eq ▸ ok)).elim
      omega
    obtain ⟨i,hi,ok⟩ := h
    obtain ⟨j,hj,gj,late⟩ := ih ⟨i,prev i hi ok,ok⟩
    exact ⟨j, by omega, gj, fun t ht hlt yes => late t ht (prev t hlt yes) yes⟩

theorem off14 {b : Nat → Bool} {k : Nat} (hk : 13 ≤ k) (bad : Slip b k) :
    ∃ s, k ≤ s+13 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+14 → ¬ Good b i := by
  by_cases h : ∃ i, k ≤ i+13 ∧ i ≤ k ∧ Good b i
  · obtain ⟨j,hj,lj,gj⟩ := h
    obtain ⟨t,lt,gt,late⟩ := last_good b k ⟨j,lj,gj⟩
    have jt : j ≤ t := Nat.le_of_not_gt fun e => late j e lj gj
    refine ⟨t+1,by omega,by omega,?_⟩
    intro i hi ui yes
    by_cases e : i ≤ k
    · exact late i (by omega) e yes
    · exact bridge gt yes lt (by omega) (by omega) bad
  · exact ⟨k-13, by omega, by omega, fun i hi ui yes =>
        h ⟨i,by omega,by omega,yes⟩⟩

/-- A run of fourteen failed starts is the shortest possible break around
a slip. The two successful windows flanking it fix forty-three samples. -/
def Splice (b : Nat → Bool) (j : Nat) : Prop :=
  ∃ p q, ((p=18 ∧ q=17) ∨ (p=2 ∧ q=5)) ∧
    (∀ i, i<28 → b (j+i) = phase p i ∧ b (j+15+i) = phase q i) ∧
    ∀ i, i<15 → (Slip b (j+i) ↔ i=0 ∨ i=1 ∨ i=4 ∨ i=10 ∨ i=13 ∨ i=14)

private theorem local_phase {b : Nat → Bool} {j : Nat} (ok : Good b j) :
    ∃ p, p ≤ 28 ∧ ∀ i, i < 28 → b (j+i) = phase p i := by
  obtain ⟨p,hp,m⟩ := ok
  by_cases w : p = 28
  · exact ⟨28, by omega, fun i hi => by rw [m _ (by omega) (by omega), w, white, white]⟩
  · refine ⟨(p+j)%28,by omega, fun i hi => ?_⟩
    rw [m _ (by omega) (by omega)]
    simp only [phase,ite_eq_right w,ite_eq_right (show (p+j)%28 ≠ 28 by omega),
      motif, Nat.mod_add_mod, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
private theorem joint : ∀ p q : Fin 29,
    (∀ i : Fin 13, phase p (15+i.val) = phase q i.val) →
    (∃ i : Fin 15, phase p i.val ≠ phase q (13+i.val)) →
    ((p.val=18 ∧ q.val=17) ∨ (p.val=2 ∧ q.val=5)) ∧
    ∀ i : Fin 15, (phase p i.val ≠ phase q (13+i.val) ↔
      i.val=0 ∨ i.val=1 ∨ i.val=4 ∨ i.val=10 ∨ i.val=13 ∨ i.val=14) := by
  decide +kernel

theorem splice {b : Nat → Bool} {j k : Nat}
    (left : Good b j) (right : Good b (j+15))
    (lo : j ≤ k) (hi : k < j+15) (bad : Slip b k) :
    Splice b j := by
  obtain ⟨p,hp,P⟩ := local_phase left
  obtain ⟨q,hq,Q⟩ := local_phase right
  have eq (i : Nat) (h : i<15) : Slip b (j+i) ↔ phase p i ≠ phase q (13+i) := by
    unfold Slip
    rw [P _ (by omega), show j+i+28 = j+15+(13+i) by omega, Q _ (by omega)]
  obtain ⟨r,sl⟩ := joint ⟨p,by omega⟩ ⟨q,by omega⟩
    (fun i => by
      change phase p (15+i.val) = phase q i.val
      rw [← P _ (by omega), ← Q _ (by omega), Nat.add_assoc])
    ⟨⟨k-j,by omega⟩, (eq (k-j) (by omega)).mp (by rwa [show j+(k-j)=k by omega])⟩
  exact ⟨p,q,r,fun i h => ⟨P i h,Q i h⟩,fun i h => (eq i h).trans (sl ⟨i,h⟩)⟩

theorem off15_or_splice {b : Nat → Bool} {k : Nat} (hk : 14 ≤ k) (bad : Slip b k) :
    (∃ s, k ≤ s+14 ∧ s ≤ k+1 ∧ ∀ i, s ≤ i → i < s+15 → ¬ Good b i) ∨
    ∃ j, j ≤ k ∧ k < j+15 ∧ Splice b j ∧ ∀ i, j < i → i < j+15 → ¬ Good b i := by
  obtain ⟨s,lo,hi,all⟩ := off14 (by omega : 13 ≤ k) bad
  by_cases l : Good b (s-1)
  · by_cases r : Good b (s+14)
    · right
      rw [show s+14 = s-1+15 by omega] at r
      exact ⟨s-1,by omega, by omega,splice l r (by omega) (by omega) bad,
        fun i u v => all i (by omega) (by omega)⟩
    · left
      refine ⟨s,by omega,by omega,fun i u v => ?_⟩
      by_cases h : i=s+14
      · rwa [h]
      · exact all i u (by omega)
  · left
    refine ⟨s-1,by omega,by omega,fun i u v => ?_⟩
    by_cases h : i=s-1
    · rwa [h]
    · exact all i (by omega) (by omega)

theorem off_forces_slip {b : Nat → Bool} {lo s : Nat} (test : QuietTest b lo)
    (start : lo ≤ s) (off : ¬ Good b s) :
    ∃ t, s ≤ t ∧ t < s+100 ∧ Slip b t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp,ok⟩ := classify test start (fun t ht he bad => no ⟨t,ht,he,bad⟩)
  exact off ⟨p,hp,fun i hi ei => ok i hi (by omega)⟩

/-! ## A finite driven right half attaining the local bound -/

open Rule30GateTrapBranching (rightStep)

def blocks (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => rightStep true (rightStep true (rightStep true (rightStep false (blocks x k))))

def sample (x t : Nat) := (blocks x t).testBit 0

def spliceSeed := 4376908629123008917481190333061586491749648110879221399

set_option maxHeartbeats 1000000 in
private theorem read_splice : ∀ i : Fin 43, sample spliceSeed i =
    (if i.val < 28 then phase 18 i else phase 2 i) := by
  decide +kernel

/-- A genuine driven right half has a slip at index 14, success at starts
0 and 15, and failure at all 14 intervening starts. No earlier history or
singleton origin is assumed. -/
theorem physical_splice :
    Slip (sample spliceSeed) 14 ∧ Good (sample spliceSeed) 0 ∧ Good (sample spliceSeed) 15 ∧
    ∀ i, 1 ≤ i → i ≤ 14 → ¬ Good (sample spliceSeed) i := by
  have eq (i : Nat) (hi : i < 43) : sample spliceSeed i =
      if i < 28 then phase 18 i else phase 2 i := read_splice ⟨i,hi⟩
  have bad : Slip (sample spliceSeed) 14 := by
    unfold Slip
    rw [eq 14 (by decide), eq (14+28) (by decide)]
    decide +kernel
  have l : Good (sample spliceSeed) 0 := by
    refine ⟨18,by omega,?_⟩
    intro i _ hi
    rw [eq i (by omega), ite_eq_left (show i < 28 by omega)]
  have r : Good (sample spliceSeed) 15 := by
    refine ⟨2,by omega,?_⟩
    intro i hi ui
    rw [eq i (by omega)]
    split
    · have shared : ∀ j : Fin 28, 15 ≤ j.val → phase 18 j = phase 2 j := by decide +kernel
      exact shared ⟨i,by omega⟩ hi
    · rfl
  exact ⟨bad,l,r,fun i hi ui ok => bridge ok r ui (by omega) (by omega) bad⟩

/-! ## Sharpness for a driven east in the component -/

/-- A finite east with white centre ticks at multiples of four. -/
def returnSeed : Nat :=
  972642040210275136858283123289591812653362

private theorem stepLow (b : Bool) {w x y : Nat} (h : x % 2^(w+1) = y % 2^(w+1)) :
    rightStep b x % 2^w = rightStep b y % 2^w := by
  have bit (i : Nat) (hi : i<w+1) : x.testBit i = y.testBit i := by
    have he := congrArg (fun z : Nat => z.testBit i) h
    simpa [Nat.testBit_mod_two_pow, hi] using he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<w
  · simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      Rule30GateTrapBranching.rightStep_bit,bit i (by omega),bit (i-1) (by omega),
      bit (i+1) (by omega)]
  · simp [Nat.testBit_mod_two_pow,hi]

private theorem blockLow {w x y : Nat} (h : x % 2^(w+4) = y % 2^(w+4)) :
    blocks x 1 % 2^w = blocks y 1 % 2^w :=
  stepLow true (stepLow true (stepLow true (stepLow false h)))

/-- The prefix 107551026 reached at sample 138, with the 26 prefixes of the closed
white set C_2 at width 27 in Condrey's safe invariants. -/
def lockRows : List Nat :=
  [1743154,2693426,10131762,11082034,19470642,26908978,27859250,36247858,43686194,
   44636466,60463410,61413682,68852018,69802290,77240626,78190898,86579506,94017842,
   94968114,99162418,103356722,107551026,110795058,111745330,127572274,128522546,132716850]

set_option maxHeartbeats 3000000 in
private theorem closed27 : ∀ z ∈ lockRows, ∀ h : Fin 16,
    blocks (2^27*h.val + z) 1 % 2^27 ∈ lockRows := by
  decide +kernel

private theorem lock_next (x : Nat) (h : x % 2^27 ∈ lockRows) :
    blocks x 1 % 2^27 ∈ lockRows := by
  let b : Fin 16 := ⟨x % 2^31 / 2^27, by omega⟩
  have e : 2^27*b.val + x%2^27 = x%2^31 := by dsimp [b]; omega
  have a := closed27 _ h b
  rw [e] at a
  exact (blockLow (w:=27) (x:=x%2^31) (y:=x) (by exact Nat.mod_mod _ _)) ▸ a

private theorem coneLow (t w x y : Nat)
    (h : x % 2^(w+4*t) = y % 2^(w+4*t)) :
    blocks x t % 2^w = blocks y t % 2^w := by
  induction t generalizing w with
  | zero => exact h
  | succ t ih =>
    exact blockLow (w:=w) (ih (w+4) (by rwa [show w+4+4*t=w+4*(t+1) by omega]))

private theorem prefix579 {x : Nat} (hx : x % 2^579 = returnSeed) (t : Nat) (ht : t ≤ 138) :
    blocks x t % 2^27 = blocks returnSeed t % 2^27 := by
  apply coneLow
  conv => rhs; rw [← hx]
  exact (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega : 27+4*t ≤ 579))).symm

private theorem after138 {x : Nat} (hx : x % 2^579 = returnSeed) (t : Nat) (ht : 138 ≤ t) :
    blocks x t % 2^27 ∈ lockRows := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases start : t=137
    · subst t
      rw [prefix579 hx _ (by omega)]
      decide +kernel
    exact lock_next _ (ih (by omega))

private theorem low_bit (x : Nat) : (x%2^27).testBit 0 = x.testBit 0 := by
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 0 < 27),Bool.true_and]

set_option maxHeartbeats 4000000 in
private theorem before138 : ∀ i : Fin 138, sample returnSeed i =
    decide (i.val=128 ∨ i.val=131) := by decide +kernel

theorem return_word {x : Nat} (hx : x % 2^579 = returnSeed) (k : Nat) :
    sample x k = true ↔ k=128 ∨ k=131 := by
  unfold sample
  rw [← low_bit]
  by_cases h : k < 138
  · rw [prefix579 hx _ (by omega), low_bit]
    have a := before138 ⟨k,h⟩
    change (blocks returnSeed k).testBit 0 = decide (k=128 ∨ k=131) at a
    rw [a,decide_eq_true_eq]
  have clean : ∀ v ∈ lockRows, Nat.testBit v 0 = false := by decide +kernel
  rw [clean _ (after138 hx k (by omega))]
  simp; omega

/-- The graph controlling the first twenty eastern cells. Four new
eastern bits are exposed when passing to the next sample. -/
def route20 (r : Nat) : List (Fin 16) → Nat
  | [] => r
  | b::bs => route20 (blocks (r + 2^20*b.val) 1 % 2^20) bs

def Reaches20 (u v : Nat) : Prop := ∃ bs, route20 u bs = v

/-- Condrey's component A: paths from 825650 and back in the graph on twenty eastern cells. -/
def InA (v : Nat) : Prop := Reaches20 825650 v ∧ Reaches20 v 825650

private theorem trans20 {u v w : Nat} (a : Reaches20 u v) (b : Reaches20 v w) :
    Reaches20 u w := by
  obtain ⟨bs,rfl⟩ := a
  obtain ⟨cs,rfl⟩ := b
  refine ⟨bs++cs,?_⟩
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih => exact ih

private theorem step20 (x t : Nat) :
    Reaches20 (blocks x t % 2^20) (blocks x (t+1) % 2^20) := by
  let y := blocks x t
  let b : Fin 16 := ⟨y % 2^24 / 2^20, by omega⟩
  have eq : y%2^20 + 2^20*b.val = y%2^24 := by dsimp [b]; omega
  refine ⟨[b],?_⟩
  change blocks (y%2^20 + 2^20*b.val) 1 % 2^20 = blocks y 1 % 2^20
  rw [eq]
  exact blockLow (w:=20) (Nat.mod_mod _ _)

private theorem forward20 (x t u : Nat) (h : t ≤ u) :
    Reaches20 (blocks x t % 2^20) (blocks x u % 2^20) := by
  induction u with
  | zero => rw [show t=0 by omega]; exact ⟨[],rfl⟩
  | succ u ih =>
    by_cases eq : t=u+1
    · subst t; exact ⟨[],rfl⟩
    exact trans20 (ih (by omega)) (step20 _ _)

theorem return_component {x : Nat} (hx : x % 2^579 = returnSeed) (t : Nat) :
    InA (blocks x t % 2^20) := by
  have init : Reaches20 825650 (blocks x 0 % 2^20) := by
    rw [blocks, ← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by decide : 20 ≤ 579)), hx]
    exact ⟨[1,0,3,1,1,0,1,0,1,1,0],by decide +kernel⟩
  refine ⟨trans20 init (forward20 x 0 t (by omega)),?_⟩
  let u := max t 138
  refine trans20 (forward20 x t u (by unfold u; omega)) ?_
  have proj : ∀ v ∈ lockRows, v%2^20=596274 ∨ v%2^20=694578 := by decide +kernel
  have r := proj _ (after138 hx u (by unfold u; omega))
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 20 ≤ 27))] at r
  rcases r with h|h
  · rw [h]; exact ⟨[4,2,1,0],by decide +kernel⟩
  · rw [h]; exact ⟨[0,4,2,1,0],by decide +kernel⟩

/-- An entire family of driven rows realizes exactly four changes.
The centre is supplied externally. No singleton prehistory is asserted. -/
private theorem four_on_prefix (x : Nat) (hx : x % 2^579 = returnSeed) :
    (∀ t, InA (blocks x t % 2^20)) ∧
    (∀ t, sample x t = true ↔ t=128 ∨ t=131) ∧
    ∀ i, Slip (sample x) i ↔ i=100 ∨ i=103 ∨ i=128 ∨ i=131 := by
  refine ⟨return_component hx,return_word hx,fun i => ?_⟩
  unfold Slip
  have a := return_word hx i
  have b := return_word hx (i+28)
  cases f : sample x i <;> cases g : sample x (i+28) <;>
    simp [f,g] at a b ⊢ <;> omega

set_option exponentiation.threshold 600 in
theorem four_attained (tail : Nat) :
    let x := returnSeed + 2^579 * tail
    (∀ t, InA (blocks x t % 2^20)) ∧
    (∀ t, sample x t = true ↔ t=128 ∨ t=131) ∧
    ∀ i, Slip (sample x) i ↔ i=100 ∨ i=103 ∨ i=128 ∨ i=131 := by
  apply four_on_prefix
  rw [Nat.add_mul_mod_self_left]
  decide +kernel

/-! ## Counting changes between two quiet stretches -/

/-- Disagreements between the next 28 samples and phase p on the calendar. -/
def distance (b : Nat → Bool) (p i : Nat) :=
  tally (fun k => if b k = phase p k then 0 else 1) i 28

/-- Exactly two black samples in the block, separated by h. -/
def Pair (b : Nat → Bool) (a h : Nat) : Prop :=
  ∀ t, a ≤ t → t < a+28 → (b t = true ↔ t=a ∨ t=a+h)

/-- The local assumptions, on the part of the orbit beginning at lo.
The departure check only concerns the 84 samples before the first
changed output and the block of 28 beginning at this output. -/
structure Tests (b : Nat → Bool) (lo : Nat) : Prop where
  quiet : QuietTest b lo
  departure : ∀ i p, lo+56 ≤ i → p ≤ 28 →
    (∀ t, i ≤ t+56 → t < i+28 → b t = phase p t) →
    Slip b i → distance b p (i+28) ≤ 2 →
    p=28 ∧ ∃ h, (h=2 ∨ h=3) ∧ Pair b (i+28) h

/-- Number of lag-28 changes in the n comparisons starting at a. -/
def slips (b : Nat → Bool) (a n : Nat) :=
  tally (fun k => if b k = b (k+28) then 0 else 1) a n

private theorem tallyAgree {f g : Nat → Nat} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → f t = g t) :
    tally f a n = tally g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (fun t u v => h t u (by omega)),h (a+n) (by omega) (by omega)]

private theorem slipsAppend (b : Nat → Bool) (a n m : Nat) :
    slips b a (n+m) = slips b a n + slips b (a+n) m := by
  unfold slips
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [← Nat.add_assoc n m, tally, ih, tally]
    simp only [Nat.add_assoc]

private theorem slipsZero {b : Nat → Bool} {a n : Nat}
    (eq : ∀ t, a ≤ t → t < a+n → ¬ Slip b t) : slips b a n = 0 := by
  unfold slips
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : b (a+n) = b (a+n+28) := by
      apply Classical.byContradiction
      intro ne
      exact eq (a+n) (by omega) (by omega) ne
    rw [tally,ih (fun t u v => eq t u (by omega)),ite_eq_left h]

private theorem slipsLast {b : Nat → Bool} {a t : Nat}
    (h : a ≤ t) (hs : Slip b t) :
    slips b a (t+1-a) = slips b a (t-a) + 1 := by
  unfold slips
  rw [show t+1-a=t-a+1 by omega,tally,show a+(t-a)=t by omega,ite_eq_right hs]

private theorem slipsMono (b : Nat → Bool) (a : Nat) {n m : Nat}
    (h : n ≤ m) : slips b a n ≤ slips b a m := by
  have e := slipsAppend b a n (m-n)
  rw [show n+(m-n)=m by omega] at e
  omega

/-- Compare the current 28-sample block with a fixed phase.
One comparison changes their distance by one in either direction
if there is a slip, and by zero otherwise. -/
theorem walk (b : Nat → Bool) (p a n : Nat) :
    distance b p a ≤ distance b p (a+n) + slips b a n ∧
    ∃ r, distance b p a + slips b a n = distance b p (a+n) + 2*r := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,0,rfl⟩
  | succ n ih =>
    obtain ⟨h,r,e⟩ := ih
    have step := slide (fun k => if b k = phase p k then 0 else 1) (a+n) 28
    rw [period] at step
    change distance b p (a+n) + _ = distance b p (a+n+1) + _ at step
    have inc : slips b a (n+1) = slips b a n + if b (a+n) = b (a+n+28) then 0 else 1 := rfl
    rw [← Nat.add_assoc a,inc]
    cases hx : b (a+n) <;> cases hy : b (a+n+28) <;> cases hz : phase p (a+n) <;>
      simp only [hx,hy,hz,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at step ⊢ <;>
      exact ⟨by omega, by first | exact ⟨r,by omega⟩ | exact ⟨r+1,by omega⟩⟩

/-- Calendar templates surrounding the nonempty group on [i,j].
The first changed output is at i+28, the last at j+28. -/
structure Bracket (b : Nat → Bool) (lo i j p q : Nat) : Prop where
  lp : p ≤ 28
  rq : q ≤ 28
  start : lo + 100 ≤ i
  order : i ≤ j
  first : Slip b i
  last : Slip b j
  before : ∀ t, i ≤ t+100 → t < i+28 → b t = phase p t
  after : ∀ t, j < t → t ≤ j+128 → b t = phase q t

variable {b : Nat → Bool} {lo i j p q : Nat}

theorem bracket (H : Tests b lo) (start : lo + 100 ≤ i) (ord : i ≤ j)
    (first : Slip b i) (last : Slip b j)
    (left : ∀ t, t+100 ≥ i → t < i → ¬ Slip b t)
    (right : ∀ t, j < t → t ≤ j+100 → ¬ Slip b t) :
    ∃ p q, Bracket b lo i j p q := by
  obtain ⟨p,hp,pre⟩ := classify (a:=i-100) H.quiet (by omega)
    (fun t u v => left t (by omega) (by omega))
  obtain ⟨q,hq,post⟩ := classify (a:=j+1) H.quiet (by omega)
    (fun t u v => right t (by omega) (by omega))
  exact ⟨p,q,hp,hq,start,ord,first,last,fun t u v => pre t (by omega) (by omega),
    fun t u v => post t (by omega) (by omega)⟩

private theorem distAt {a : Nat} (h : ∀ t, a ≤ t → t < a+28 → b t = phase q t) :
    distance b p a = dist p q a := by
  apply tallyAgree
  intro t u v
  rw [h t u v]
  cases phase p t <;> cases phase q t <;> rfl

/-- Every unit of endpoint Hamming distance costs a slip and all
additional slips come in pairs. -/
theorem cost (B : Bracket b lo i j p q) :
    ∃ r, slips b i (j+1-i) = dist p q (j+1) + 2*r := by
  obtain ⟨r,e⟩ := (walk b p i (j+1-i)).2
  have le := B.order
  rw [show i+(j+1-i)=j+1 by omega,
      distAt (q:=p) (fun t u v => B.before t (by omega) v),
      (distances B.lp B.lp i).1 rfl, Nat.zero_add,
      distAt (q:=q) (fun t u v => B.after t (by omega) (by omega))] at e
  exact ⟨r,e⟩

private theorem firstBlock (B : Bracket b lo i j p q) :
    slips b i 28 = distance b p (i+28) := by
  let f := fun k => if b k = phase p k then 0 else 1
  have shift (n : Nat) : tally (fun k => f (k+28)) i n = tally f (i+28) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tally,tally,ih,show i+n+28=i+28+n by omega]
  unfold slips
  refine Eq.trans ?_ (shift 28)
  apply tallyAgree
  intro t u v
  dsimp only [f]
  rw [B.before t (by omega) v, period]
  cases phase p t <;> cases b (t+28) <;> rfl

/-- A return to the same phase costs at least twice the number of changed
outputs in the first 28 samples after departure.
Pad the right end by 28 quiet comparisons so short groups are included. -/
theorem roundTrip (B : Bracket b lo i j p p) :
    2 * distance b p (i+28) ≤ slips b i (j+1-i) := by
  have ord := B.order
  have step := (walk b p (i+28) (j+1-i)).1
  rw [show i+28+(j+1-i)=j+29 by omega,
      distAt (a:=j+29) (q:=p) (fun t u v => B.after t (by omega) (by omega)),
      (distances B.lp B.lp (j+29)).1 rfl] at step
  have no : slips b (j+1) 28 = 0 := by
    apply slipsZero
    intro t u v h
    apply h
    rw [B.after t (by omega) (by omega),B.after (t+28) (by omega) (by omega),period]
  have add := slipsAppend b i (j+1-i) 28
  rw [show i+(j+1-i)=j+1 by omega,no,Nat.add_comm (j+1-i),slipsAppend,
      firstBlock B] at add
  omega

private theorem pairLower {h : Nat} (B : Bracket b lo i j 28 28)
    (eh : h=2 ∨ h=3) (ps : Pair b (i+28) h) : 2 ≤ slips b i 28 := by
  have second : Slip b (i+h) := by
    have bh : b (i+h+28) = true :=
      (ps _ (by omega) (by omega)).mpr (Or.inr (by omega))
    unfold Slip
    rw [bh,B.before _ (by omega) (by omega),white]
    decide
  have fst := slipsLast (Nat.le_refl _) B.first
  have snd := slipsLast (Nat.le_add_right i h) second
  have monotone := slipsMono b i (show i+1-i ≤ i+h-i by omega)
  have upper := slipsMono b i (show i+h+1-i ≤ 28 by omega)
  omega

theorem smallReturn (H : Tests b lo) (B : Bracket b lo i j p p)
    (small : slips b i (j+1-i) ≤ 4) :
    p=28 ∧ slips b i (j+1-i) = 4 ∧ ∃ h, (h=2 ∨ h=3) ∧ Pair b (i+28) h := by
  have bound := roundTrip B
  have start := B.start
  obtain ⟨r,h,eh,ps⟩ := H.departure i p (by omega) B.lp
    (fun t u v => B.before t (by omega) v) B.first (by omega)
  subst p
  have lower := pairLower B eh ps
  rw [firstBlock B] at lower
  exact ⟨rfl,by omega,h,eh,ps⟩

/-- Lower bounds and parity for all pairs of rhythms. -/
theorem groupCost (H : Tests b lo) (B : Bracket b lo i j p q) :
    4 ≤ slips b i (j+1-i) ∧
    ((p=28 ∧ q=28) → slips b i (j+1-i) % 2 = 0) ∧
    ((p=28 ∧ q<28 ∨ q=28 ∧ p<28) →
      5 ≤ slips b i (j+1-i) ∧ slips b i (j+1-i) % 2 = 1) ∧
    (p<28 → q<28 → 6 ≤ slips b i (j+1-i) ∧ slips b i (j+1-i) % 2 = 0) := by
  obtain ⟨r,e⟩ := cost B
  obtain ⟨same,cross,both⟩ := distances B.lp B.rq (j+1)
  by_cases h : p=q
  · subst q
    rw [same rfl] at e
    by_cases low : slips b i (j+1-i) ≤ 4
    · obtain ⟨hp,hn,_⟩ := smallReturn H B low
      omega
    · omega
  · have hp := B.lp
    have hq := B.rq
    by_cases w : p=28 ∨ q=28
    · rw [cross h w] at e
      omega
    · obtain ⟨a,c⟩ := both h (by omega) (by omega)
      omega

private theorem earlier {a n r : Nat} (h : r < slips b a n) :
    ∃ t, a ≤ t ∧ t < a+n ∧ Slip b t ∧ r ≤ slips b a (t-a) := by
  induction n with
  | zero =>
    change r < 0 at h
    omega
  | succ n ih =>
    by_cases h' : r < slips b a n
    · obtain ⟨t,u,v,s,e⟩ := ih h'
      exact ⟨t,u,by omega,s,e⟩
    have step : slips b a (n+1) = slips b a n + if b (a+n) = b (a+n+28) then 0 else 1 := rfl
    rw [step] at h
    split at h
    · omega
    · rename_i ne
      exact ⟨a+n,by omega,by omega,ne,by rw [show a+n-a=n by omega]; omega⟩

theorem bracket_four (H : Tests b lo) (start : lo + 100 ≤ i) (ord : i ≤ j)
    (first : Slip b i) (last : Slip b j)
    (left : ∀ t, t+100 ≥ i → t < i → ¬ Slip b t)
    (right : ∀ t, j < t → t ≤ j+100 → ¬ Slip b t) :
    ∃ a c d e, i ≤ a ∧ a<c ∧ c<d ∧ d<e ∧ e ≤ j ∧
      Slip b a ∧ Slip b c ∧ Slip b d ∧ Slip b e := by
  obtain ⟨p,q,B⟩ := bracket H start ord first last left right
  have count := (groupCost H B).1
  obtain ⟨e,u,v,s,w⟩ := earlier (b:=b) (a:=i) (n:=j+1-i) (r:=3) (by omega)
  obtain ⟨d,u',v',s',w'⟩ := earlier (b:=b) (a:=i) (n:=e-i) (r:=2) (by omega)
  obtain ⟨c,u'',v'',s'',w''⟩ := earlier (b:=b) (a:=i) (n:=d-i) (r:=1) (by omega)
  obtain ⟨a,u₀,v₀,s₀,_⟩ := earlier (b:=b) (a:=i) (n:=c-i) (r:=0) (by omega)
  exact ⟨a,c,d,e,u₀,by omega,by omega,by omega,by omega,s₀,s'',s',s⟩

/-- The final local exclusions. The old phase is white and the new
pair, when present, has black only at positions zero and h. -/
structure Ends (b : Nat → Bool) (lo : Nat) : Prop where
  short : ∀ a, lo+84 ≤ a →
    ¬ (∀ t, a ≤ t+84 → t ≤ a+2+84 → (b t = true ↔ t=a ∨ t=a+2))
  isolated : ∀ t, lo+24 ≤ t → b t = true →
    (∀ u, t < u → u ≤ t+28 → b u = false) →
    ∃ u, t ≤ u+24 ∧ u < t ∧ b u = true
  doubles : ∀ a h, lo+56 ≤ a → (h=2 ∨ h=3) →
    (∀ t, a ≤ t+56 → t < a → b t = false) →
    Pair b a h → Pair b (a+28) h →
    ¬ ((∀ t, a+56 ≤ t → t < a+84 → b t = false) ∨ Pair b (a+56) h)

variable {a h t : Nat}

/-- The return from a pair to a blank block uses at most two changes.
Each of them must delete a black sample. -/
private theorem decreasing (B : Bracket b lo i j 28 28)
    (four : slips b i (j+1-i) = 4)
    (gap : h=2 ∨ h=3) (pair : Pair b (i+28) h)
    (loT : i+28 ≤ t) (hiT : t ≤ j)
    (hit : b (t+28) = true) : b t = true := by
  have d1 := distAt (b:=b) (a:=j+1) (p:=28) (q:=28)
    (fun u l r => B.after u (by omega) (by omega))
  rw [(distances B.lp B.lp (j+1)).1 rfl] at d1
  have left := pairLower B gap pair
  have de := firstBlock B
  cases eq : b t with
  | true => rfl
  | false =>
    have up := slide (fun k => if b k = phase 28 k then 0 else 1) t 28
    rw [white,white,eq,hit] at up
    change distance b 28 t + 1 = distance b 28 (t+1) + 0 at up
    have e := slipsAppend b i 28 (j+1-(i+28))
    rw [show 28+(j+1-(i+28))=j+1-i by omega] at e
    have f := slipsAppend b (i+28) (t-(i+28)) (j+1-t)
    rw [show t-(i+28)+(j+1-t)=j+1-(i+28) by omega,
        show i+28+(t-(i+28))=t by omega] at f
    have g := (walk b 28 (i+28) (t-(i+28))).1
    rw [show i+28+(t-(i+28))=t by omega] at g
    have h' := (walk b 28 (t+1) (j+1-(t+1))).1
    rw [show t+1+(j+1-(t+1))=j+1 by omega] at h'
    have l := slipsAppend b t 1 (j+1-(t+1))
    rw [show 1+(j+1-(t+1))=j+1-t by omega] at l
    omega

private theorem predecessor (down : ∀ t, a ≤ t → t ≤ j → b (t+28) = true → b t = true)
    {k : Nat} (ak : a ≤ t) (tk : t ≤ k) (kj : k ≤ j)
    (r : (t-a)%28=(k-a)%28) (hit : b k = true) : b t = true := by
  by_cases near : k < t+28
  · rwa [show t=k by omega]
  · have d := down (k-28) (by omega) (by omega) (by rwa [show k-28+28=k by omega])
    exact predecessor down (k:=k-28) ak (by omega) (by omega) (by omega) d
termination_by k

/-- A final black needs a companion among the preceding 24 observations.
With only deletions possible, the two residues must therefore end together. -/
private theorem packed (E : Ends b lo) (B : Bracket b lo i j 28 28)
    (four : slips b i (j+1-i) = 4)
    (gap : h=2 ∨ h=3) (pair : Pair b (i+28) h) :
    (j-(i+28))%28=h ∧ i+28+h ≤ j ∧
    ∀ t, i+28 ≤ t → t ≤ j →
      (b t = true ↔ (t-(i+28))%28 = 0 ∨ (t-(i+28))%28 = h) := by
  have ord := B.order
  have start := B.start
  have final : b j = true := by
    have f := B.last
    unfold Slip at f
    rw [B.after (j+28) (by omega) (by omega),white] at f
    cases hx : b j with
    | false => exact False.elim (f hx)
    | true => rfl
  have prior (t : Nat) (u : i ≤ t) (v : b t = true) : i+28 ≤ t := by
    by_cases e : t < i+28
    · rw [B.before t (by omega) e,white] at v
      contradiction
    · omega
  have low := prior _ ord final
  obtain ⟨y,yp,yj,hit⟩ := E.isolated j (by omega) final
    (fun t u v => (B.after t u (by omega)).trans (white t))
  have lowy := prior y (by omega) hit
  have down (t : Nat) := decreasing B four gap pair (t:=t)
  have support (t : Nat) (u : i+28 ≤ t) (v : t ≤ j) (ht : b t = true) :
      (t-(i+28))%28 = 0 ∨ (t-(i+28))%28 = h := by
    let k := i+28 + (t-(i+28))%28
    have g : b k = true := predecessor down (by unfold k; omega) (by unfold k; omega)
      v (by unfold k; omega) ht
    have e := (pair k (by unfold k; omega) (by unfold k; omega)).mp g
    unfold k at e
    omega
  have ry := support y lowy (by omega) hit
  have rj := support j low (Nat.le_refl _) final
  have lastPair : y+h = j ∧ (y-(i+28))%28 = 0 ∧ (j-(i+28))%28 = h := by omega
  refine ⟨by omega,by omega,fun t u v => ⟨support t u v, ?_⟩⟩
  rintro (zero | next)
  · exact predecessor down u (by omega) (by omega) (by omega) hit
  · exact predecessor down u (by omega) (by omega) (by omega) final

private theorem noSecond (E : Ends b lo) (B : Bracket b lo i j 28 28)
    (four : slips b i (j+1-i) = 4)
    (gap : h=2 ∨ h=3) (pair : Pair b (i+28) h) : j=i+28+h := by
  obtain ⟨lastH,low,block⟩ := packed E B four gap pair
  have start := B.start
  by_cases e : j < i+28+28
  · omega
  · have pairAt (k : Nat) (a : i+28 ≤ k) (z : (k-(i+28))%28 = 0)
        (v : k ≤ j) (w : k < i+28+84) : Pair b k h := by
      intro t u bnd
      by_cases f : t ≤ j
      · rw [block t (by omega) f]
        omega
      · rw [B.after t (by omega) (by omega),white]
        simp only [Bool.false_eq_true, false_iff]
        omega
    have second := pairAt (i+28+28) (by omega) (by omega) (by omega) (by omega)
    apply False.elim
    apply E.doubles (i+28) h (by omega) gap
      (fun t u v => (B.before t (by omega) v).trans (white t)) pair second
    by_cases g : i+28+56 ≤ j
    · exact Or.inr (pairAt (i+28+56) (by omega) (by omega) g (by omega))
    · exact Or.inl (fun t u v => (B.after t (by omega) (by omega)).trans (white t))

/-- Equality in the four-change bound permits just one 101 or 1001 event.
The conclusion describes every sample in both quiet flanks and the gap. -/
private theorem pair_shape (H : Tests b lo) (E : Ends b lo) (B : Bracket b lo i j p q)
    (four : slips b i (j+1-i) = 4) :
    p=28 ∧ q=28 ∧ ∃ h, (h=2 ∨ h=3) ∧ j=i+28+h ∧
      ∀ t, i ≤ t+100 → t ≤ j+128 → (b t = true ↔ t=i+28 ∨ t=i+28+h) := by
  have prices := groupCost H B
  have hp := B.lp
  have hq := B.rq
  have w : p=28 := by omega
  have x : q=28 := by omega
  subst p q
  obtain ⟨_,_,h,gap,pair⟩ := smallReturn H B (by omega)
  have lastJ := noSecond E B four gap pair
  refine ⟨rfl,rfl,h,gap,lastJ,?_⟩
  intro t u v
  by_cases low : t < i+28
  · rw [B.before t u low,white]
    simp only [Bool.false_eq_true, false_iff]
    omega
  by_cases hi : t ≤ j
  · exact pair t (by omega) (by omega)
  rw [B.after t (by omega) v,white]
  simp only [Bool.false_eq_true, false_iff]
  omega

/-- In a four-slip group the only possible excursion is 1001. The
alternative 101 would have 128 white samples on each side, whereas
84 on each side are already excluded by the short test. -/
theorem equality (H : Tests b lo) (E : Ends b lo) (B : Bracket b lo i j p q)
    (four : slips b i (j+1-i) = 4) :
    p=28 ∧ q=28 ∧ j=i+31 ∧
      ∀ t, i ≤ t+100 → t ≤ j+128 → (b t = true ↔ t=i+28 ∨ t=i+31) := by
  obtain ⟨hp,hq,h,gap,lastJ,record⟩ := pair_shape H E B four
  rcases gap with rfl | rfl
  · have hi := B.start
    exact False.elim (E.short (i+28) (by omega) (fun t u v => record t (by omega) (by omega)))
  · exact ⟨hp,hq,lastJ,record⟩

/-- A triple that cannot grow in either direction would already have four
members. This works even when the changes form an infinite chain. -/
theorem local_four {b : Nat → Bool} {lo k : Nat} (test : Tests b lo)
    (hk : lo+300 ≤ k) (bad : Slip b k) :
    ∃ i j l m, k ≤ i+300 ∧ i<j ∧ j<l ∧ l<m ∧ m ≤ k+300 ∧
      Slip b i ∧ Slip b j ∧ Slip b l ∧ Slip b m := by
  apply Classical.byContradiction
  intro no
  have grow (i j : Nat) (u : k ≤ i+200) (v : j ≤ k+200) (ij : i ≤ j)
      (si : Slip b i) (sj : Slip b j) :
      (∃ t, i ≤ t+100 ∧ t < i ∧ Slip b t) ∨ (∃ t, j < t ∧ t ≤ j+100 ∧ Slip b t) := by
    apply Classical.byContradiction
    intro stop
    obtain ⟨a,c,d,e,lb,ac,cd,de,ub,sa,sc,sd,se⟩ :=
      bracket_four test (by omega : lo+100 ≤ i) ij si sj
        (fun t h g s => stop (.inl ⟨t,h,g,s⟩)) (fun t h g s => stop (.inr ⟨t,h,g,s⟩))
    exact no ⟨a,c,d,e,by omega,ac,cd,de,by omega,sa,sc,sd,se⟩
  have two : ∃ i j, k ≤ i+100 ∧ i<j ∧ j ≤ k+100 ∧ Slip b i ∧ Slip b j := by
    rcases grow k k (by omega) (by omega) (by omega) bad bad with ⟨t,h,g,s⟩ | ⟨t,h,g,s⟩
    · exact ⟨t,k,h,g,by omega,s,bad⟩
    · exact ⟨k,t,by omega,h,g,bad,s⟩
  have three : ∃ i j l, k ≤ i+200 ∧ i<j ∧ j<l ∧ l ≤ k+200 ∧ Slip b i ∧ Slip b j ∧ Slip b l := by
    obtain ⟨i,j,u,ij,v,si,sj⟩ := two
    rcases grow i j (by omega) (by omega) (by omega) si sj with ⟨t,h,g,s⟩ | ⟨t,h,g,s⟩
    · exact ⟨t,i,j,by omega,g,ij,by omega,s,si,sj⟩
    · exact ⟨i,j,t,by omega,ij,h,by omega,si,sj,s⟩
  obtain ⟨i,j,l,u,ij,jl,v,si,sj,sl⟩ := three
  rcases grow i l u v (by omega) si sl with ⟨t,h,g,s⟩ | ⟨t,h,g,s⟩
  · exact no ⟨t,i,j,l,by omega,g,ij,jl,by omega,s,si,sj,sl⟩
  · exact no ⟨i,j,l,t,by omega,ij,jl,h,by omega,si,sj,sl,s⟩

/-! ## Deadlines for the single seed -/

open Rule30Diagonals Rule30Jen Rule30FourLeftSides Rule30FourFrontsBase
open Rule30FourFronts Rule30SeedLeftSide Rule30EdgeLocation

private theorem high (j k : Nat) (hj : 58288 ≤ j) (hk : j ≤ k) (hu : k ≤ 87866) :
    F wdA0 j + k ≤ F wdA0 k + j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j = k+1
    · subst j; exact Nat.le_refl _
    have ht := ih (by omega) (by omega)
    have hb := bA0_high k (by omega) (by omega)
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [F_black wdA0 l hb]
    omega

/-- The staggered ages in EdgeLocation are covered by the two A0 front bounds. -/
theorem front : Settled 87866 16 176968 := by
  intro i v hi hu age
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i = (j : Int) := ⟨i.toNat, by omega⟩
  change D j (v+16) = D j v
  by_cases h : j ≤ 58288
  · rw [seed_low (v+16) (by omega) h, seed_low v (by omega) h]
    exact Sp_add_mul A0_return j v 1
  · have q := high j 87866 (by omega) (by omega) (by omega)
    rw [FA0_87866] at q
    exact (seed_eq_A0_from_F (j:=j) (t:=v) (by omega) (by omega) 1).2

def Tail (T : Nat) : Prop :=
  ∀ t ≥ T, cell t 0 = false ↔ ∃ k : Nat, t = T + 4*k

def samples (T k : Nat) : Bool := cell (T+4*k) 1

/-- The finite centre comparison forces simultaneous discrepancies at
both neighbours on a white tick. The lag p is arbitrary. -/
theorem finite_lag {a p : Nat} (hp : 0 < p) (old : 176968 ≤ a+p)
    (hc : ∀ t, a ≤ t → t+87835 ≤ 2*a+p → cell (t+p) 0 = cell t 0) :
    ∃ t, a ≤ t ∧ t+87836 ≤ 2*a+p ∧ cell t 0 = false ∧ cell (t+p) 0 = false ∧
      cell t 1 ≠ cell (t+p) 1 ∧ cell t (-1) ≠ cell (t+p) (-1) := by
  obtain ⟨i,hi,w,v,f,g⟩ := white_witness (u:=a) (s:=a+p)
    (by decide : 0 < 16) (by omega) (settled_later front old) (by omega) (fun i hi => by
      rw [show a+p+i=a+i+p by omega]
      exact hc _ (by omega) (by omega))
  refine ⟨a+i,by omega,by omega,v,?_⟩
  rw [show a+i+p=a+p+i by omega]
  exact ⟨w,Ne.symm f,Ne.symm g⟩

/-- On a finite stretch of the centre, only the white dates matter. -/
theorem sampled_lag {T a p : Nat} (ha : T ≤ a) (hp : 0 < p) (old : 176968 ≤ a+4*p)
    (run : ∀ t, a ≤ t → t+87835 ≤ 2*a+8*p →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ k, a ≤ T+4*k ∧ T+4*k+87836 ≤ 2*a+4*p ∧ samples T k ≠ samples T (k+p) := by
  have hc (t : Nat) (l : a ≤ t) (u : t+87835 ≤ 2*a+4*p) :
      cell (t+4*p) 0 = cell t 0 := by
    have same : cell (t+4*p) 0 = false ↔ cell t 0 = false := by
      rw [run _ (by omega) (by omega),run _ l (by omega)]
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k-p,by omega⟩
      · rintro ⟨k,hk⟩
        exact ⟨k+p,by omega⟩
    cases f : cell (t+4*p) 0 <;> cases g : cell t 0 <;> simp [f,g] at same ⊢
  obtain ⟨t,l,u,w,_,f,_⟩ := finite_lag (by omega : 0 < 4*p) old hc
  obtain ⟨k,hk⟩ := (run _ l (by omega)).mp w
  refine ⟨k,by omega,by omega,?_⟩
  unfold samples
  rw [← hk,show T+4*(k+p)=t+4*p by omega]
  exact f

/-- The 112-tick comparison used for the departure count. -/
theorem one {T a : Nat} (h : Tail T) (ha : T ≤ a) (old : 176968 ≤ a+112) :
    ∃ k, a ≤ T+4*k ∧ T+4*k+87724 ≤ 2*a ∧ Slip (samples T) k := by
  obtain ⟨k,l,u,f⟩ := sampled_lag ha (by decide : 0 < 28) old
    (fun t v _ => h t (by omega))
  exact ⟨k,l,by omega,f⟩

/-- Only a finite centre segment is required. The 14 failed starts
are consecutive in sample time, hence spaced four ticks apart. -/
theorem finite_off {T a : Nat} (ha : T ≤ a) (old : 176804 ≤ a)
    (run : ∀ t, a ≤ t → t+87456 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+13)+87564 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+14 → ¬ Good (samples T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (T:=T) (a:=a+52) (by omega)
    (by decide : 0 < 28) (by omega) (fun t l u => run _ (by omega) (by omega))
  obtain ⟨s,u,v,w⟩ := off14 (b:=samples T) (by omega : 13 ≤ k) hs
  exact ⟨s,by omega,by omega,w⟩

/-- Either fifteen consecutive windows fail, or the interruption
between two successes has exactly the six prescribed changes. -/
theorem finite_alternative {T a : Nat} (ha : T ≤ a) (old : 176800 ≤ a)
    (run : ∀ t, a ≤ t → t+87444 ≤ 2*a → (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    (∃ s, a ≤ T+4*s ∧ T+4*(s+14)+87552 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+15 → ¬ Good (samples T) i) ∨
    ∃ j, a ≤ T+4*j ∧ T+4*(j+15)+87552 ≤ 2*a ∧ Splice (samples T) j ∧
      ∀ i, j < i → i < j+15 → ¬ Good (samples T) i := by
  obtain ⟨k,hk,lim,hs⟩ := sampled_lag (T:=T) (a:=a+56) (by omega)
    (by decide : 0 < 28) (by omega) (fun t l u => run _ (by omega) (by omega))
  rcases off15_or_splice (b:=samples T) (by omega : 14 ≤ k) hs with
    ⟨s,u,v,w⟩ | ⟨s,u,v,w,g⟩
  · exact .inl ⟨s,by omega,by omega,w⟩
  · exact .inr ⟨s,by omega,by omega,w,g⟩

/-- For an infinite 0111 tail every such interval qualifies. -/
theorem off_deadline {T a : Nat} (h : Tail T) (ha : T ≤ a) (old : 176804 ≤ a) :
    ∃ s, a ≤ T+4*s ∧ T+4*(s+13)+87564 ≤ 2*a ∧
      ∀ i, s ≤ i → i < s+14 → ¬ Good (samples T) i :=
  finite_off ha old (fun t l _ => h t (by omega))

theorem four {T a : Nat} (h : Tail T) (ha : T+124 ≤ a) (old : 175656 ≤ a)
    (test : Tests (samples T) 31) :
    ∃ i j l m, a ≤ T+4*i ∧ i<j ∧ j<l ∧ l<m ∧ T+4*m+84124 ≤ 2*a ∧
      Slip (samples T) i ∧ Slip (samples T) j ∧ Slip (samples T) l ∧ Slip (samples T) m := by
  obtain ⟨k,hk,lim,hs⟩ := one (a:=a+1200) h (by omega) (by omega)
  obtain ⟨i,j,l,m,lo,ij,jl,lm,hi,u,v,w,x⟩ := local_four test (k:=k) (by omega) hs
  exact ⟨i,j,l,m,by omega,ij,jl,lm,by omega,u,v,w,x⟩

end Ruliology.CellularAutomata.Rule30Quiet

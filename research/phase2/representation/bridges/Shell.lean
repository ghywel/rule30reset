import Five
import Ruliology.CellularAutomata.Rule30MaskedRepeatLags
import Ruliology.CellularAutomata.Rule30DilationAndHigherMoments
import Ruliology.CellularAutomata.Rule30TuringReductions
import Ruliology.CellularAutomata.Rule30LinearSpeedup

/-! The same local tests on a moving interval express all three prizes.
An arbitrary incoming colour is allowed in every interval. The masked repeat bound gives explicit synchronization ages.
S43 excludes joint clocks even on shorter intervals at large ages. -/
namespace PhaseTwo.Shell
open PhaseTwo.Reader PhaseTwo.Reader.Cmd PhaseTwo.Five
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30DrivenWindow
open Rule30DrivenWindow.Carpet Rule30DrivenLogWindow Rule30DilationAndHigherMoments
open Rule30Problem3 Rule30LinearSpeedup Rule30TuringReductions

abbrev Trace := Nat → Bool
abbrev Stream := Nat → Cmd

def Pass (r : Stream) (x : Trace) (n : Nat) : Prop :=
  ∀ t, n/3 ≤ t → t < 3*n → x t = run (r t) (x (t-1))

def Repeats (x : Trace) (n p : Nat) : Prop :=
  ∀ t, n ≤ t → t+p < 3*n → x (t+p) = x t

def loss (x : Trace) (n : Nat) :=
  (traceDiscDm x (3*n) - traceDiscDm x n).natAbs

variable {q : Nat → Int} {r : Stream} {x y : Trace}

theorem actual (hx : Follows r x) (n : Nat) (hn : 15 ≤ n) : Pass r x n :=
  fun t l _ => hx.step t (by omega)

theorem agree (hx : Follows r x) {n : Nat} (hn : 15 ≤ n)
    (py : Pass r y n) {i : Nat} (l : n/3 ≤ i) (_u : i < n) (hi : hard (r i)) :
    ∀ t, i ≤ t → t < 3*n → y t = x t := by
  intro t lt ut
  induction lt with
  | refl =>
    rw [py _ l ut, hx.step _ (by omega)]
    cases h : r i <;> simp [h, hard,run] at *
  | @step t h ih =>
    change i ≤ t at h
    rw [py _ (by omega) ut, hx.step _ (by omega), Nat.succ_sub_one, ih (by omega)]

private theorem fixed {a t : Nat} (ha : 5 ≤ a) (ht : a ≤ t)
    (f : Follows r x) (bad : ∀ i, a ≤ i → i < 3*a → ¬hard (r i)) (hu : t+2 < 3*a) :
    x (t+1) = x t := by
  rw [f.step _ (by omega), f.unresolved (by omega) (bad _ (by omega) (by omega))
    (bad _ (by omega) (by omega))]
  rfl

/-- S43. A quantitative obstruction for a periodic pair. -/
def threshold (p : Nat) := 2^((WireLog.base p).log2+5)

theorem obstruction {p a : Nat} (hp : 0 < p) (ha : threshold p ≤ a)
    (hc : Window cell 0 a (2*a-3) p) (he : Window cell 1 a (2*a-3) p) : False := by
  let k := (WireLog.base p).log2
  have large : 2^(k+1) ≤ a := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k+1 ≤ k+5)) ha
  have big : 2^5 ≤ a := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ k+5)) ha
  have lg : k+5 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha
  have west : West cell := fun _ _ _ => rfl
  have edge : LeftmostAt cell 0 (-(0:Nat) : Int) := by
    constructor
    · rfl
    · intro i h
      simp [cell, show i ≠ 0 by omega]
  have v := leftmost_masked_margin_log_three west edge hp large hc
    (fun t l u => by rw [hc t l u, he t l u])
  change 2*a-3 + 3*a.log2 < 2*a+3*(k+2)+0 at v
  omega

/-- Apply Mamaladze's finite-repeat theorem with no fixed-lag cutoff.
Already the pair after masking the eastern site on black ticks is enough. -/
theorem short {p a b : Nat} (hp : 0 < p) (ha : 1 ≤ a) (hb : a + p + (a+p) ≤ b)
    (hc : Window cell 0 a b p) (he : Window cell 1 a b p) : False := by
  have h := Rule30MaskedRepeatLags.singleton_observed_repeat_bound_succ
    (T:=0) (a:=a) (b:=a+p) (n:=a+p) (by omega) (by omega) (by
      intro s hs
      simp only [Nat.zero_add, Rule30GapRepetitions.observed, Rule30GapRepetitions.freeRight,
        center, show a+p+s = a+s+p by omega,
        hc (a+s) (by omega) (by omega),he (a+s) (by omega) (by omega)])
  omega

theorem resets (ok : FiveFits q) {a : Nat} (ha : 5 ≤ a) :
    (∃ i, a ≤ i ∧ i < 3*a ∧ hard (mid (q i))) ∧
    (∃ i, a ≤ i ∧ i < 3*a ∧ hard (near q center i)) := by
  obtain ⟨l,r⟩ := tracks ok
  constructor
  · apply Classical.byContradiction; intro nh
    have bad : ∀ i, a ≤ i → i < 3*a → ¬hard ((mid ∘ q) i) :=
      fun i a b c => nh ⟨i,a,b,c⟩
    have east : ∀ i, a ≤ i → i+1 < 3*a → cell i 1 = !cell i 0 :=
      fun i b c => by
        obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
        exact (Five.local_read ok j (by omega)).1.2.2.2
          (l.unresolved (by omega) (bad _ b (by omega)) (bad _ (by omega) c))
    apply short (a:=a) (b:=3*a-2) (p:=1) (by decide) (by omega) (by omega)
    · intro t b c
      exact fixed (by omega) b l bad (by omega)
    · intro t b c
      have e : cell (t+1) 0 = cell t 0 := fixed (by omega) b l bad (by omega)
      rw [east _ (by omega) (by omega), east t b (by omega),e]
  · apply Classical.byContradiction; intro nh
    have bad : ∀ i, a ≤ i → i < 3*a → ¬hard ((near q center) i) :=
      fun i a b c => nh ⟨i,a,b,c⟩
    have mid : ∀ i, a ≤ i → i+2 < 3*a → cell i 0 = !cell i 1 := by
      intro i b c
      have d : cell i 2 = !cell i 1 := by
        obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
        exact (Five.local_read ok j (by omega)).2.2.2.2
          (r.unresolved (by omega) (bad _ b (by omega)) (bad _ (by omega) (by omega)))
      have e : rule (cell i 0) (cell i 1) (cell i 2) = cell i 1 := fixed (by omega) b r bad c
      rw [d] at e
      cases w : cell i 1 <;> cases v : cell i 0 <;> simp [w,v,rule] at *
    apply short (a:=a) (b:=3*a-2) (p:=1) (by decide) (by omega) (by omega)
    · intro t b c
      have e : cell (t+1) 1 = cell t 1 := fixed (by omega) b r bad (by omega)
      rw [mid _ (by omega) (by omega),mid t b (by omega),e]
    · intro t b c
      exact fixed (by omega) b r bad (by omega)

def start := 15

def Reads (r : Stream) (x : Trace) : Prop :=
  ∀ n, start ≤ n → ∀ y, Pass r y n → ∀ t, n ≤ t → t < 3*n → y t = x t

theorem sync (ok : FiveFits q) :
    Reads (mid ∘ q) center ∧ Reads (near q center) (fun t => cell t 1) := by
  obtain ⟨l,r⟩ := tracks ok
  constructor
  · intro n hn y pass t lo hi
    unfold start at hn
    obtain ⟨i,li,ui,ri⟩ := (resets ok (a:=n/3) (by omega)).1
    exact agree l (by omega) pass li (by omega) ri t (by omega) hi
  · intro n hn y pass t lo hi
    unfold start at hn
    obtain ⟨i,li,ui,ri⟩ := (resets ok (a:=n/3) (by omega)).2
    exact agree r (by omega) pass li (by omega) ri t (by omega) hi

theorem transfer (h : Reads r x) {n p : Nat} (hn : start ≤ n) (py : Pass r y n)
    (rep : Repeats y n p) : Repeats x n p := by
  intro t l u
  rw [←h n hn y py (t+p) (by omega) u, ←h n hn y py t l (by omega)]
  exact rep t l u

/-- The east instruction consults the preceding candidate centre.
Allow enough history to synchronize the centre before the eastern test starts. -/
def Joint (q : Nat → Int) (x y : Trace) (n : Nat) : Prop :=
  (∀ t, (n/3-1)/3 ≤ t → t < 3*n → x t = run (mid (q t)) (x (t-1))) ∧
  Pass (near q x) y n

theorem joint_sync (ok : FiveFits q) {n : Nat} (hn : 3*start+3 ≤ n)
    (j : Joint q x y n) :
    (∀ t, n/3-1 ≤ t → t < 3*n → x t = center t) ∧
    (∀ t, n ≤ t → t < 3*n → y t = cell t 1) := by
  have cx : ∀ t, n/3-1 ≤ t → t < 3*n → x t = center t := by
    intro t l u
    let i := min t n
    have ip : Pass (mid ∘ q) x i :=
      fun s h k => j.1 s (by dsimp [i] at h; omega) (by dsimp [i] at k; omega)
    exact (sync ok).1 i (by dsimp [i]; omega) x ip t (by dsimp [i]; unfold start at hn; omega)
      (by dsimp [i]; unfold start at hn; omega)
  refine ⟨cx,(sync ok).2 n (by omega) y ?_⟩
  intro t l u
  have h := j.2 t l u
  unfold near at h ⊢
  rw [cx _ (by omega) (by omega)] at h
  exact h

/-- Unconditional two-output exclusion, even with free initial colours. -/
theorem pair (ok : FiveFits q) {n p : Nat} (hn : 48 ≤ n) (hp : 0 < p) (small : 2*p ≤ n) :
    ¬∃ x y, Joint q x y n ∧ Repeats x n p ∧ Repeats y n p := by
  rintro ⟨f,g,j,rf,rg⟩
  have : 3*start+3 ≤ n := hn
  obtain ⟨e,d⟩ := joint_sync ok this j
  apply short (a:=n) (b:=3*n) hp (by omega) (by omega)
  · intro t l u
    change center (t+p) = center t
    rw [←e (t+p) (by omega) (by omega),←e t (by omega) (by omega)]
    exact rf _ l (by omega)
  · intro t l u
    rw [←d (t+p) (by omega) (by omega),←d t (by omega) (by omega)]
    exact rg _ l (by omega)

/-- At a fixed lag the shorter length n−3 suffices past S43's threshold. -/
theorem near_double (ok : FiveFits q) {n p : Nat} (hn : 48 ≤ n) (hp : 0 < p)
    (big : threshold p ≤ n) (j : Joint q x y n) :
    ¬∀ t, n ≤ t → t+p < 2*n-3 → x (t+p) = x t ∧ y (t+p) = y t := by
  intro h
  obtain ⟨e,d⟩ := joint_sync ok hn j
  apply obstruction hp big
  · intro t l u
    change center (t+p) = center t
    rw [←e (t+p) (by omega) (by omega),←e t (by omega) (by omega)]
    exact (h t l u).1
  · intro t l u
    rw [←d (t+p) (by omega) (by omega),←d t (by omega) (by omega)]
    exact (h t l u).2

/-- Dropping the eastern conjunct and weakening the time quantifier to
arbitrarily late n would solve the first prize. -/
theorem period_iff (ok : FiveFits q) :
    Problem1 ↔ ∀ p, 0 < p → ∀ N, ∃ n, N ≤ n ∧
      ¬ ∃ x, Pass (mid ∘ q) x n ∧ Repeats x n p := by
  constructor
  · intro h p hp N
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨N+start+p+1,p,hp,?_⟩
    intro t ht
    have accept : ∃ x, Pass (mid ∘ q) x t ∧ Repeats x t p :=
      Classical.byContradiction fun e => bad ⟨t,by omega,e⟩
    obtain ⟨f,u,v⟩ := accept
    exact transfer (sync ok).1 (by omega) u v t (by omega) (by omega)
  · rintro h ⟨T,p,hp,ep⟩
    obtain ⟨n,l,u⟩ := h p hp (T+15)
    exact u ⟨center,actual (tracks ok).1 n (by omega),fun t a _ => ep t (by omega)⟩

private theorem loss_eq {n : Nat} (e : ∀ t, n ≤ t → t < 3*n → y t = x t) :
    loss y n = loss x n := by
  have a : ∀ i, i ≤ 2*n → traceDiscDm y (n+i) - traceDiscDm y n =
      traceDiscDm x (n+i) - traceDiscDm x n := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc,traceDiscDm,traceDiscDm,e _ (by omega) (by omega)]
      have := ih (by omega)
      omega
  have := a (2*n) (by omega)
  unfold loss
  rw [show 3*n = n+2*n by omega, this]

/-- Every allowed reading on the measured interval has the same signed excess.
The equivalence uses moving intervals, including those starting off powers of two. -/
theorem balance_iff (ok : FiveFits q) :
    Problem2 ↔ ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n →
      ∀ x, Pass (mid ∘ q) x n → k * loss x n ≤ n := by
  rw [(moving_dilation_and_rational_shell_equivalences.1 3 (by decide))]
  constructor
  · intro h k hk
    obtain ⟨N,hn⟩ := h k hk
    refine ⟨N+start,?_⟩
    intro n l x px
    rw [loss_eq ((sync ok).1 n (by omega) x px)]
    exact hn n (by omega)
  · intro h k hk
    obtain ⟨N,hn⟩ := h k hk
    exact ⟨N+15,fun n l => hn n (by omega) center (actual (tracks ok).1 n (by omega))⟩

/-- On the very same intervals every unit-slope machine has to break one local
instruction arbitrarily late. No simulation time is charged to the examiner. -/
theorem machine_iff (ok : FiveFits q) :
    Problem3 ↔ ∀ (M : Machine) (f : Trace), Computes M f (fun t => t+1) →
      ∀ N, ∃ n, N ≤ n ∧ ¬ Pass (mid ∘ q) f n := by
  constructor
  · intro h M f cf N
    apply Classical.byContradiction
    intro bad
    have ev : ∃ K, ∀ t, K ≤ t → f t = center t := by
      refine ⟨N+start+1,?_⟩
      intro t ht
      have good : Pass (mid ∘ q) f t := Classical.byContradiction fun e => bad ⟨t,by omega,e⟩
      exact (sync ok).1 t (by omega) f good t (by omega) (by omega)
    have hf : HardLinear f := (hard_shift_and_eventually_eq_iff.2.2 f center ev).1.mpr h
    exact hf ⟨M,1,by simpa using cf⟩
  · intro h
    rw [problem3_unit_slope_and_quantifier_equivalences.1]
    rintro ⟨M,hm⟩
    obtain ⟨n,l,u⟩ := h M center hm 15
    exact u (actual (tracks ok).1 n l)

#print axioms sync
#print axioms joint_sync
#print axioms pair
#print axioms near_double
#print axioms period_iff
#print axioms balance_iff
#print axioms machine_iff

/-- All the information used by both readers, before choosing either state. -/
def label (i : Int) := (mid i, east i false, east i true)

/-- A periodic label word would force both cells to repeat after discarding
at most 2p−1 initial ticks. This gives a linear, uniform exclusion. -/
theorem label_bound (ok : FiveFits q) {a b p : Nat} (ha : 5 ≤ a) (hp : 0 < p)
    (eq : ∀ t, a ≤ t → t+p < b → label (q (t+p)) = label (q t)) :
    b+2 < 2*a+6*p := by
  obtain ⟨l,r⟩ := tracks ok
  have c : Window cell 0 (a+p-1) b p := by
    intro t h j
    apply l.lag hp (by omega)
    intro i e f
    exact congrArg Prod.fst (eq i (by omega) (by omega))
  have e : Window cell 1 (a+2*p-1) b p := by
    intro t h j
    apply r.lag hp (by omega)
    intro i d f
    have same : cell (i+p-1) 0 = cell (i-1) 0 := by
      rw [show i+p-1 = i-1+p by omega]
      exact c (i-1) (by omega) (by omega)
    have hq := eq i (by omega) (by omega)
    unfold near center
    rw [same]
    cases cell (i-1) 0
    · exact congrArg (fun v => v.2.1) hq
    · exact congrArg (fun v => v.2.2) hq
  apply Classical.byContradiction
  intro bad
  exact short hp (by omega) (by omega) (fun t h j => c t (by omega) j) e

/-- Under an accepted centre clock, a masked disagreement occurs strictly
before the last comparison. Both western and eastern bits flip. -/
theorem white_split (ok : FiveFits q) {n p : Nat} (hn : 48 ≤ n) (hp : 0 < p)
    (small : 2*p < n) (j : Joint q x y n) (h : Repeats x n p) :
    ∃ t, n ≤ t ∧ t+p+1 < 3*n ∧ x t = false ∧ x (t+p) = false ∧
      y (t+p) ≠ y t ∧ cell (t+p) (-1) ≠ cell t (-1) ∧
      (cell t (-1) = y t ↔ x (t+1) = false) := by
  obtain ⟨cx,ey⟩ := joint_sync ok hn j
  have c : Window cell 0 n (3*n) p := by
    intro t l u
    change center (t+p) = center t
    rw [←cx (t+p) (by omega) (by omega),←cx t (by omega) (by omega)]
    exact h _ l u
  have split : ∃ t, n ≤ t ∧ t+p+1 < 3*n ∧ cell t 0 = false ∧ cell (t+p) 1 ≠ cell t 1 := by
    apply Classical.byContradiction
    intro no
    have z := Rule30MaskedRepeatLags.singleton_observed_repeat_bound_succ
      (T:=0) (a:=n) (b:=n+p) (n:=n+p) (by omega) (by omega) (by
        intro s hs
        have hd : cell (n+s) 0 = false → cell (n+s+p) 1 = cell (n+s) 1 := by
          intro w
          exact Classical.byContradiction fun e => no ⟨n+s,by omega,by omega,w,e⟩
        simp only [Nat.zero_add, Rule30GapRepetitions.observed, Rule30GapRepetitions.freeRight,
          center, show n+p+s = n+s+p by omega, c (n+s) (by omega) (by omega)]
        cases v : cell (n+s) 0
        · rw [hd v]
        · rfl)
    omega
  obtain ⟨t,l,u,w,d⟩ := split
  have wc := c t l (by omega)
  have nc : cell (t+p+1) 0 = cell (t+1) 0 := by
    rw [show t+p+1 = t+1+p by omega]; exact c _ (by omega) (by omega)
  refine ⟨t,l,u,?_,?_,?_,?_,?_⟩
  · rw [cx _ (by omega) (by omega)]; exact w
  · rw [cx _ (by omega) (by omega)]; exact wc.trans w
  · rw [ey _ (by omega) (by omega),ey _ (by omega) (by omega)]; exact d
  · rw [show (-1:Int)=0-1 by decide,cell_left (t+p),cell_left t,nc,wc,w]
    cases cell (t+1) 0 <;> cases v : cell (t+p) 1 <;> cases r : cell t 1 <;> simp [v,r] at *
  · rw [cx _ (by omega) (by omega),ey _ (by omega) (by omega)]
    unfold center
    rw [show (-1:Int)=0-1 by decide,cell_left t,w,show (0:Int)+1=1 by decide]
    cases cell (t+1) 0 <;> cases cell t 1 <;> decide

#print axioms label_bound
#print axioms white_split

/-- The tests always admit the seed. The first joint instruction is at least tick five. -/
theorem inhabited (ok : FiveFits q) {n : Nat} (hn : 48 ≤ n) :
    Joint q center (fun t => cell t 1) n := by
  obtain ⟨c,e⟩ := tracks ok
  exact ⟨fun t l _ => c.step t (by omega),actual e n (by omega)⟩

#print axioms inhabited

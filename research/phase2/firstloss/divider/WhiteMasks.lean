module
public import Ruliology.CellularAutomata.Rule30FirstLossBounds

/-! A source at the closing white b. Distances in 'row' increase towards the west.
The two phases need not lie on the same orbit until the clock is imposed. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30AgedLeftDiagonals Rule30RelaxedWindows Rule30FirstLossBounds
open Rule30RootedWhiteReturns (Column)
open Rule30RecurrentStrip (Reset)
open Rule30ZeroBoundaryLanes (testBit_pack)
set_option autoImplicit false

abbrev Bits := Nat → Bool
def row (x : Bits) (k : Nat) := backCol x k 0
def Dry (r : Bits) (w : Nat) := ∀ j n, j + 1 + n ≤ w → ¬ Reset r j n
def Live (x : Bits) (n : Nat) := Dry (row x) (2*n)
def Same (x y : Bits) (n : Nat) := ∀ i, i < n → x i = y i
def source (d : Nat → Column) (b s i : Nat) := d (b-1) (s+i)
def pulse (x y : Bits) (i : Nat) := xor (x i) (y i)
def Admits (z : Bits) (n : Nat) : Prop :=
  ∃ x y, Live x n ∧ Live y n ∧ Same (pulse x y) z n

variable {x y z r : Bits} {m n w : Nat}

private theorem dry_congr (h : ∀ i, i ≤ w → x i = y i) (u : Dry x w) : Dry y w := by
  rintro j l hl ⟨hl1, hl2, hl3, hl4⟩
  exact u j l hl ⟨hl1, (h j (by omega)).trans hl2, fun k hk =>
    (h _ (by omega)).trans (hl3 k hk), (h _ hl).trans hl4⟩

private theorem win_eq (h : Same x y n) (k : Nat) (hk : k ≤ n) :
    win x k 0 = win y k 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [win, win, testBit_pack, testBit_pack]
  by_cases lo : i < k
  · simp [lo,h i (by omega)]
  · simp [lo]

theorem row_eq (h : Same x y n) (k : Nat) (hk : k ≤ 2*n) : row x k = row y k := by
  obtain ⟨_,_,ev,od⟩ := backPolys_spec (k/2)
  unfold row
  by_cases he : k = 2*(k/2)
  · rw [he,ev,ev,win_eq h (k/2) (by omega)]
  · have ho : k = 2*(k/2)+1 := by omega
    rw [ho,od,od,win_eq h _ (by omega), Nat.zero_add, h (k/2) (by omega)]

theorem live_congr (h : Same x y n) (u : Live x n) : Live y n :=
  dry_congr (row_eq h) u

private theorem shift_back (q : Bits) (s k t : Nat) :
    backCol (fun i => q (s+i)) k t = backCol q k (s+t) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    match k with
    | 0 | 1 => rfl
    | k+2 =>
      simp only [backCol,ih k (by omega),ih (k+1) (by omega),Nat.add_assoc]

variable {d : Nat → Column} {a b s t e : Nat}

theorem read_source (hd : Recurrence d) (wb : White d b) (s k : Nat) (h : k ≤ b) :
    row (source d b s) k = d (b-k) s := by
  unfold row source
  rw [shift_back,Nat.add_zero,backCol_eq_strip hd wb k h]

/-- Both bounding whites count. The rightmost 2n steps lie in the interval
when a + 2n ≤ b. This equivalence also covers dates before one full clock. -/
theorem live_iff (hd : Recurrence d) (wb : White d b) (s : Nat) (h : 2*n ≤ b) :
    Live (source d b s) n ↔ ¬ Catch d (b-2*n) b s := by
  constructor
  · rintro dry ⟨j,l,hj,hl,hr,u,v,w'⟩
    let i := b-(j+1+l)
    apply dry i l (by unfold i; omega)
    refine ⟨hr,?_,?_,?_⟩
    · rw [read_source hd wb _ _ (by omega), show b-i=j+1+l by unfold i; omega]
      exact w'
    · intro k hk
      rw [read_source hd wb _ _ (by unfold i; omega),show b-(i+1+k)=j+1+(l-1-k) by unfold i; omega]
      exact v _ (by omega)
    · rw [read_source hd wb _ _ (by unfold i; omega),show b-(i+1+l)=j by unfold i; omega]
      exact u
  · rintro miss j l hj ⟨hr,u,v,w'⟩
    let i := b-(j+1+l)
    refine miss ⟨i,l,by unfold i; omega,by unfold i; omega,hr,?_,?_,?_⟩
    · rw [read_source hd wb _ _ (by omega)] at w'
      exact w'
    · intro k hk
      have bit := v (l-1-k) (by omega)
      rw [read_source hd wb _ _ (by omega),show b-(j+1+(l-1-k))=i+1+k by unfold i; omega] at bit
      exact bit
    · rw [read_source hd wb _ _ (by omega),show b-j=i+1+l by unfold i; omega] at u
      exact u

/-- Rejection of the observed XOR forces a catch on a specified pair of dates. -/
theorem forced (hd : Recurrence d) (wb : White d b) (room : a+2*n ≤ b)
    (bad : ¬ Admits (pulse (source d b s) (source d b t)) n) :
    Catch d a b s ∨ Catch d a b t := by
  have fit (k : Nat) (miss : ¬ Catch d a b k) : Live (source d b k) n := by
    apply (live_iff hd wb k (by omega)).mpr
    rintro ⟨j,l,hj,hl,hr⟩
    exact miss ⟨j,l,by omega,hl,hr⟩
  apply Classical.byContradiction
  intro h
  exact bad ⟨_,_,fit s (fun v => h (.inl v)),fit t (fun v => h (.inr v)),fun _ _ => rfl⟩

/-! No dead ends in the tree of unclosed clocks. -/

private def Danger (x : Bits) (w : Nat) : Prop :=
  ∃ j l, j+l = w ∧ l%3 = 1 ∧ x j = false ∧ ∀ i, i < l → x (j+1+i) = true

private theorem safe_pair (u : Dry r w) (chooseBit : r (w+1) = true ↔ Danger r w) :
    Dry r (w+2) := by
  rintro j l hj ⟨hr,h0,h1,h2⟩
  by_cases h : j+1+l ≤ w
  · exact u j l h ⟨hr,h0,h1,h2⟩
  by_cases g : j+1+l = w+1
  · have o := chooseBit.mpr ⟨j,l,by omega,hr,h0,h1⟩
    rw [g,o] at h2
    contradiction
  have hl : 0 < l := by omega
  have val := h1 (l-1) (by omega)
  rw [show j+1+(l-1)=w+1 by omega] at val
  obtain ⟨k,p,kp,hp,k0,k1⟩ := chooseBit.mp val
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · have f := k1 (j-k-1) (by omega)
    rw [show k+1+(j-k-1)=j by omega,h0] at f
    contradiction
  · omega
  · have f := h1 (k-j-1) (by omega)
    rw [show j+1+(k-j-1)=k by omega,k0] at f
    contradiction

/-- The next odd cell can always be set so that *either* even cell is safe. -/
theorem extend_one (u : Live x n) : ∃ y, Same x y n ∧ Live y (n+1) := by
  classical
  let c := decide (Danger (row x) (2*n))
  let y := fun i => if i=n then xor c ((backPolys n).2 (win x n 0)) else x i
  have h : Same x y n := by intro i hi; simp [y,Nat.ne_of_lt hi]
  refine ⟨y,h,?_⟩
  have val : row y (2*n+1) = c := by
    rw [row,(backPolys_spec n).2.2.2,←win_eq h n (by omega),Nat.zero_add]
    simp [y]
  have same : Danger (row x) (2*n) ↔ Danger (row y) (2*n) := by
    constructor
    · rintro ⟨j,l,g,r1,h0,h1⟩
      refine ⟨j,l,g,r1,(row_eq h j (by omega)).symm.trans h0,?_⟩
      exact fun k hk => (row_eq h _ (by omega)).symm.trans (h1 k hk)
    · rintro ⟨j,l,g,r1,h0,h1⟩
      refine ⟨j,l,g,r1,(row_eq h j (by omega)).trans h0,?_⟩
      exact fun k hk => (row_eq h _ (by omega)).trans (h1 k hk)
  rw [Live, Nat.mul_succ]
  apply safe_pair (live_congr h u)
  rw [val]
  exact (decide_eq_true_iff).trans same

theorem extend (u : Live x n) (h : n ≤ m) : ∃ y, Same x y n ∧ Live y m := by
  induction m with
  | zero =>
    have eq : n = 0 := by omega
    subst n; exact ⟨x,fun _ _ => rfl,u⟩
  | succ k ih =>
    by_cases hk : n ≤ k
    case neg =>
      have eq : n = k+1 := by omega
      subst n; exact ⟨x,fun _ _ => rfl,u⟩
    obtain ⟨v,hv,av⟩ := ih hk
    obtain ⟨f,hf,af⟩ := extend_one av
    exact ⟨f,fun i hi => (hv i hi).trans (hf i (by omega)),af⟩

def offset (x : Bits) (p : Nat) : Bits := fun i => x (p+i)
def ClockMiss (q : Bits) (p n : Nat) : Prop :=
  (∀ i, q (i+2*p) = q i) ∧ (∃ j, j < p ∧ q j ≠ q (p+j)) ∧
    Live q n ∧ Live (offset q p) n

/-- Any two independent, surviving records of length m can occur on one
clock with unequal halves if the half-period is strictly greater than m.
Only local recurrence about the closing white is asserted. -/
theorem paste {p : Nat} (hp : m < p) (u : Live x m) (v : Live y m) :
    ∃ q, ClockMiss q p m ∧ Same x q m ∧ Same y (offset q p) m := by
  let Q := fun k => if k < p then (if k = m then false else x k)
                        else (if k = p+m then true else y (k-p))
  let q := fun i => Q (i % (2*p))
  have hx : Same x q m := by
    intro i h
    unfold q Q
    rw [Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
  have hy : Same y (offset q p) m := by
    intro i h
    unfold offset q Q
    rw [Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show p+i-p=i by omega]
  refine ⟨q,⟨?_,⟨m,hp,?_⟩,live_congr hx u,live_congr hy v⟩,hx,hy⟩
  · intro i; simp [q]
  · unfold q Q
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_left hp,ite_eq_right (by omega : ¬p+m<p)]
    simp

/-- A complete criterion for masks observable in an arbitrarily deep local
window when the half-clock can be made longer than that observation. -/
theorem local_iff :
    Admits z n ↔ ∀ m p : Nat, n ≤ m → m < p →
      ∃ q, ClockMiss q p m ∧ Same (pulse q (offset q p)) z n := by
  constructor
  · rintro ⟨x,y,u,v,h⟩ m p hm hp
    obtain ⟨x',hx,ux⟩ := extend u hm
    obtain ⟨y',hy,vy⟩ := extend v hm
    obtain ⟨q,qm,qx,qy⟩ := paste hp ux vy
    refine ⟨q,qm,?_⟩
    intro i hi
    rw [← h i hi, pulse, pulse, ← qx i (by omega), ← qy i (by omega), hx i hi,hy i hi]
  · intro h
    obtain ⟨q,qm,hq⟩ := h n (n+1) (by omega) (by omega)
    exact ⟨_,_,qm.2.2.1,qm.2.2.2,hq⟩

private theorem unequal_at_loss (hd : Recurrence d) (wb : White d b)
    (loss : FirstLoss d a e) (ab : a < b) (s : Nat) :
    ¬ Same (source d b s) (source d b (s+2^e)) (b-a) := by
  intro h
  have eq := row_eq h (b-(a+1)) (by omega)
  rw [read_source hd wb _ _ (by omega),read_source hd wb _ _ (by omega),
      show b-(b-(a+1))=a+1 by omega,loss.flip] at eq
  cases l : d (a+1) s <;> simp [l] at eq

/-- Any closing-source test proving the absence of ordered pairs at clock
2p transfers to the original dates. No assumption on the second interval. -/
theorem at_loss (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (s : Nat)
    (room : a+2*n ≤ b) (exclude : ∀ q, ¬ ClockMiss q (2^e) n) :
    Catch d a b s ∨ Catch d a b (s+2^e) := by
  let p := 2^e
  let q := source d b s
  have child : PeriodFrom (d (a+1)) 0 (2*p) := by
    intro i _
    rw [show i+2*p=i+2^e+2^e by unfold p; omega,loss.flip,loss.flip,Bool.not_not]
  have lt := ab.1
  have hq := Rule30DoublingLanes.period_between_whites hd clocks loss.white child ab (b-1)
    (by omega) (by omega)
  have per (i) : q (i+2*p) = q i := by
    unfold q source
    rw [←Nat.add_assoc]
    exact hq _ (by omega)
  have trans : offset q p = source d b (s+2^e) := by
    funext i; simp only [offset, q, source, p, Nat.add_assoc]
  have different : ∃ j, j < p ∧ q j ≠ q (p+j) := by
    apply Classical.byContradiction
    intro none
    have same (i : Nat) : q i = q (p+i) := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        have pos : 0 < p := Nat.two_pow_pos _
        by_cases l : i < p
        · exact Classical.byContradiction (fun ne => none ⟨i,l,ne⟩)
        have h := ih (i-p) (by omega)
        rw [show p+(i-p)=i by omega] at h
        rw [show p+i=(i-p)+2*p by omega,per,h]
    apply unequal_at_loss hd ab.2.1 loss lt s
    rw [←trans]
    exact fun i _ => same i
  have fit (k : Nat) (miss : ¬ Catch d a b k) : Live (source d b k) n := by
    apply (live_iff hd ab.2.1 k (by omega)).mpr
    rintro ⟨j,l,hj,hl,hr⟩
    exact miss ⟨j,l,by omega,hl,hr⟩
  apply Classical.byContradiction
  intro h
  refine exclude q ⟨per,different,fit s (fun v => h (.inl v)),?_⟩
  rw [show offset q (2^e) = source d b (s+2^e) from trans]
  exact fit _ (fun v => h (.inr v))

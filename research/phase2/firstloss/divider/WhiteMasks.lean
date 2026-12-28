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

/-- Both bounding whites count. The reversal is valid for odd widths too. -/
theorem dry_iff (hd : Recurrence d) (wb : White d b) (s : Nat) (h : w ≤ b) :
    Dry (row (source d b s)) w ↔ ¬ Catch d (b-w) b s := by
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

theorem live_iff (hd : Recurrence d) (wb : White d b) (s : Nat) (h : 2*n ≤ b) :
    Live (source d b s) n ↔ ¬ Catch d (b-2*n) b s := dry_iff hd wb s h

theorem miss_dry (hd : Recurrence d) (wb : White d b) (room : a+w ≤ b)
    (miss : ¬ Catch d a b s) : Dry (row (source d b s)) w := by
  apply (dry_iff hd wb s (by omega)).mpr
  rintro ⟨j,l,hj,hl,hr⟩
  exact miss ⟨j,l,by omega,hl,hr⟩

/-- Rejection of the observed XOR forces a catch on a specified pair of dates. -/
theorem forced (hd : Recurrence d) (wb : White d b) (room : a+2*n ≤ b)
    (bad : ¬ Admits (pulse (source d b s) (source d b t)) n) :
    Catch d a b s ∨ Catch d a b t := by
  have fit (k : Nat) (miss : ¬ Catch d a b k) : Live (source d b k) n :=
    miss_dry hd wb room miss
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
def ClockMissAt (q : Bits) (p w : Nat) : Prop :=
  (∀ i, q (i+2*p) = q i) ∧ (∃ j, j < p ∧ q j ≠ q (p+j)) ∧
    Dry (row q) w ∧ Dry (row (offset q p)) w
def ClockMiss (q : Bits) (p n : Nat) : Prop := ClockMissAt q p (2*n)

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

theorem loss_clock (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (s : Nat) :
    (∀ i, source d b s (i+2*2^e) = source d b s i) ∧
    (∃ j, j < 2^e ∧ source d b s j ≠ source d b s (2^e+j)) := by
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
  exact ⟨per,different⟩

/-- Any exclusion on one clock transfers to the original two dates.
No assumption on the second interval. -/
theorem at_loss_width (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (s : Nat)
    (room : a+w ≤ b) (exclude : ∀ q, ¬ ClockMissAt q (2^e) w) :
    Catch d a b s ∨ Catch d a b (s+2^e) := by
  have trans : offset (source d b s) (2^e) = source d b (s+2^e) := by
    funext i; simp only [offset,source,Nat.add_assoc]
  obtain ⟨per,ne⟩ := loss_clock hd clocks loss ab s
  apply Classical.byContradiction
  intro h
  refine exclude _ ⟨per,ne,miss_dry hd ab.2.1 room (fun v => h (.inl v)),?_⟩
  rw [trans]
  exact miss_dry hd ab.2.1 room (fun v => h (.inr v))

theorem at_loss (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (s : Nat)
    (room : a+2*n ≤ b) (exclude : ∀ q, ¬ ClockMiss q (2^e) n) :
    Catch d a b s ∨ Catch d a b (s+2^e) :=
  at_loss_width hd clocks loss ab s room exclude

/-- Prepend k copies of the same source bit. -/
def pad (c : Bool) (v : Bits) (k : Nat) : Bits :=
  fun i => if i < k then c else v (i-k)

def Flat (x : Bits) (k : Nat) : Prop := ∀ i, i < k → x i = x 0

variable {k : Nat} {c : Bool}

theorem unroll (x : Bits) (k : Nat) : row x (k+2) =
    xor (row (offset x 1) k) (row x (k+1) || row x k) := by
  unfold row offset; rw [shift_back x 1 k 0]; rfl

theorem initial (x : Bits) : row x 0 = false ∧ row x 1 = x 0 ∧ row x 2 = x 0 := by
  refine ⟨rfl,rfl,?_⟩
  rw [unroll]
  change xor false (x 0 || false) = x 0
  simp

/-- Immediately after a constant record of k source ticks. -/
theorem boundary (hk : 0 < k) (f : Flat x k) :
    row x (2*k+1) = xor (x 0) (x k) ∧
    row x (2*k+2) = (xor (x 0) (x k) && (xor (x 0) (decide (k%2=0)))) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      change row x (1+2) = _ ∧ row x (2+2) = _
      rw [unroll  x 2,unroll x 1,(initial _).2.2,(initial _).2.1,
          (initial _).2.2,(initial _).2.1]
      simp only [offset,Nat.add_zero]
      cases x 0 <;> cases x 1 <;> decide
    have w := ih (x := x) (by omega) (fun i hi => f _ (by omega))
    have v := ih (x := offset x 1) (by omega) (by
      intro i h
      unfold offset
      rw [Nat.add_zero,f (1+i) (by omega), f 1 (by omega)])
    simp only [offset,Nat.add_zero, Nat.add_comm 1 k, f 1 (by omega)] at v
    rw [f k (by omega),Bool.xor_self,Bool.false_and] at w
    rw [show 2*(k+1)+1=2*k+1+2 by omega, show 2*(k+1)+2=2*k+2+2 by omega]
    rw [unroll x (2*k+2),unroll x (2*k+1),w.1,w.2,v.1,v.2]
    have even : decide ((k+1)%2=0) = !decide (k%2=0) := by
      apply Bool.eq_iff_iff.mpr; simp; omega
    rw [even]
    cases x 0 <;> cases x (k+1) <;> cases decide (k%2=0) <;> decide

theorem blank (f : Flat x k) (j : Nat) (lo : 3 ≤ j) (hi : j ≤ 2*k) :
    row x j = false := by
  let i := (j-1)/2
  have w := boundary (x:=x) (show 0 < i by unfold i; omega)
    (fun z hz => f _ (by unfold i at hz; omega))
  rw [f i (by unfold i; omega),Bool.xor_self,Bool.false_and] at w
  rcases (show j=2*i+1 ∨ j=2*i+2 by unfold i; omega) with h|h
  · rw [h,w.1]
  · rw [h,w.2]

private theorem parity (f : Flat x k) (hk : 0 < k) (change : x k ≠ x 0)
    (u : Live x n) (room : k < n) :
    x 0 ≠ decide (k%2=0) := by
  have v := boundary hk f
  have w : xor (x 0) (x k) = true := by
    revert change; cases x k <;> cases x 0 <;> decide
  rw [w,Bool.true_and] at v
  intro q
  rw [q,Bool.xor_self] at v
  refine u (2*k) 1 (by omega) ⟨by decide,?_,?_,v.2⟩
  · by_cases small : k=1
    · subst k; exact (initial x).2.2.trans q
    · exact blank f _ (by omega) (by omega)
  · intro i hi; rw [show i=0 by omega]; exact v.1

/-- If both dates miss, the first run of discrepancies can only be a pair
of constant blocks. A simultaneous colour change would close a singleton. -/
theorem flat_of_pulses (u : Live x n) (v : Live y n) (room : k ≤ n)
    (h : ∀ i, i < k → x i ≠ y i) : Flat x k ∧ Flat y k := by
  induction k with
  | zero => exact ⟨fun _ hi => by omega, fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨f,g⟩ := ih (by omega) (fun i hi => h i (by omega))
    have a := h 0 (by omega)
    have b := h k (by omega)
    have same : x k = x 0 ↔ y k = y 0 := by
      revert a b; cases x k <;> cases y k <;> cases x 0 <;> cases y 0 <;> decide
    have eq : x k = x 0 := by
      apply Classical.byContradiction
      intro bad
      have pos : 0 < k := by by_cases z : k = 0; · exact (bad (by rw [z])).elim
                             omega
      have q := parity f pos bad u (by omega)
      have w := parity g pos (fun e => bad (same.mpr e)) v (by omega)
      revert a q w
      cases x 0 <;> cases y 0 <;> cases decide (k%2=0) <;> decide
    constructor
    · intro i hi; by_cases l : i=k
      · rw [l,eq]
      · exact f _ (by omega)
    · intro i hi; by_cases l : i=k
      · rw [l,same.mp eq]
      · exact g _ (by omega)

theorem pad_flat (c : Bool) (v : Bits) (k : Nat) : Flat (pad c v k) k := by
  intro i hi; unfold pad; rw [ite_eq_left hi,ite_eq_left (by omega)]

/-- Zero is the final white of the blank interval when k ≥ 2. -/
def tail (c : Bool) (v : Bits) (k j : Nat) := row (pad c v k) (2*k+j)

theorem tail_zero (c : Bool) (v : Bits) (hk : 2 ≤ k) : tail c v k 0 = false :=
  blank (pad_flat c v k) _ (by omega) (by omega)

private theorem pad_offset (c : Bool) (v : Bits) (k : Nat) :
    offset (pad c v (k+1)) 1 = pad c v k := by
  funext i; unfold offset pad
  simp only [show (1+i<k+1) = (i<k) from propext (by omega),show 1+i-(k+1) = i-k by omega]

theorem tail_first (c : Bool) (v : Bits) (hk : 1 ≤ k) :
    tail c v (k+1) 1 = tail c v k 1 := by
  unfold tail
  rw [show 2*(k+1)+1=2*k+1+2 by omega,unroll,pad_offset,
      blank (pad_flat c v (k+1)) (2*k+1+1) (by omega) (by omega),
      blank (pad_flat c v (k+1)) (2*k+1) (by omega) (by omega)]
  simp

/-- One additional initial tick applies the inverse triangular update. -/
theorem tail_step (c : Bool) (v : Bits) (k j : Nat) :
    tail c v (k+1) (j+2) =
      xor (tail c v k (j+2)) (tail c v (k+1) (j+1) || tail c v (k+1) j) := by
  unfold tail
  rw [show 2*(k+1)+(j+2)=2*(k+1)+j+2 by omega, unroll, pad_offset,
      show 2*(k+1)+j=2*k+(j+2) by omega,show 2*k+(j+2)+1=2*(k+1)+(j+1) by omega]

private theorem twice {s : Bits} {p : Nat} (h : ∀ r, 2 ≤ r → s (r+p) = s r) (k : Nat)
    (hk : 2 ≤ k) : s (k+p*2) = s k := by
  rw [show k+p*2=k+p+p by omega,h _ (by omega),h _ hk]

private theorem double_period {s input : Bits} {p : Nat}
    (step : ∀ r, 2 ≤ r → s (r+1) = xor (s r) (input r))
    (hp : ∀ r, 2 ≤ r → input (r+p) = input r) (k : Nat) (hk : 2 ≤ k) :
    s (k+p*2) = s k := by
  have f (m : Nat) : xor (s (k+m+p)) (s (k+m)) = xor (s (k+p)) (s k) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show k+(m+1)+p=k+m+p+1 by omega,show k+(m+1)=k+m+1 by omega,
          step _ (by omega),step (k+m) (by omega),hp _ (by omega),← ih]
      cases s (k+m+p) <;> cases s (k+m) <;> cases input (k+m) <;> rfl
  have l := f p
  rw [show k+p*2=k+p+p by omega]
  revert l; cases s (k+p+p) <;> cases s (k+p) <;> cases s k <;> decide

theorem tail_period (c : Bool) (v : Bits) (l j k : Nat) (hk : 2 ≤ k) (hj : j ≤ l+1) :
    tail c v (k+2^l) j = tail c v k j := by
  induction l generalizing k j with
  | zero =>
    by_cases eq : j=0
    · subst j; rw [tail_zero c v hk, tail_zero c v (by omega)]
    rw [show j=1 by omega]; exact tail_first c v (by omega)
  | succ l ih =>
    rw [Nat.pow_succ]
    by_cases lo : j ≤ l+1
    · exact twice (s:=fun r => tail c v r j) (fun r hr => ih _ _ hr lo) _ hk
    rw [show j=l+2 by omega]
    apply double_period (s:=fun r => tail c v r (l+2))
      (input:=fun r => tail c v (r+1) (l+1) || tail c v (r+1) l)
      (fun r _ => tail_step c v r l) _ _ hk
    intro r hr
    rw [show r+2^l+1=r+1+2^l by omega,ih (l+1) _ (by omega) (by omega),
        ih l _ (by omega) (by omega)]

theorem live_tail (c : Bool) (v : Bits) (hk : 2 ≤ k) (h : Nat) :
    Live (pad c v k) (k+h) ↔ Dry (tail c v k) (2*h) := by
  let q := pad c v k
  constructor
  · rintro u j l le ⟨hr,h0,h1,h2⟩
    refine u (2*k+j) l (by omega) ⟨hr,h0,?_,?_⟩
    · intro i hi; rw [show 2*k+j+1+i=2*k+(j+1+i) by omega]; exact h1 i hi
    · rw [show 2*k+j+1+l=2*k+(j+1+l) by omega]; exact h2
  · rintro v' j l le ⟨hr,h0,h1,h2⟩
    by_cases hge : 2*k ≤ j
    · refine v' (j-2*k) l (by omega) ⟨hr,?_,?_,?_⟩
      · rw [tail,show 2*k+(j-2*k)=j by omega]; exact h0
      · intro i hi; rw [tail,show 2*k+(j-2*k+1+i)=j+1+i by omega]; exact h1 i hi
      · rw [tail,show 2*k+(j-2*k+1+l)=j+1+l by omega]; exact h2
    have z (i : Nat) (hi : 3 ≤ i) (hj : i ≤ 2*k) : row q i = false :=
      blank (pad_flat c v k) i hi hj
    have a1 := h1 0 (by omega)
    have small : j ≤ 1 := by
      by_cases bo : 2 ≤ j
      · exfalso; exact Bool.noConfusion ((z (j+1) (by omega) (by omega)).symm.trans a1)
      · omega
    have pair : row q 2 = row q 1 := (initial q).2.2.trans (initial q).2.1.symm
    by_cases jj : j=1
    · subst j; rw [show 1+1+0=2 by omega,pair,h0] at a1; contradiction
    have jj0 : j=0 := by omega
    subst j
    by_cases one : l=1
    · subst l; rw [show 0+1+1=2 by omega,pair] at h2
      exact Bool.noConfusion (h2.symm.trans a1)
    · exact Bool.noConfusion ((z 3 (by omega) (by omega)).symm.trans (h1 2 (by omega)))

theorem live_period (c : Bool) (v : Bits) (hk : 2 ≤ k) (h : Nat) :
    Live (pad c v (k+2^(2*h-1))) (k+2^(2*h-1)+h) ↔ Live (pad c v k) (k+h) := by
  rw [live_tail _ _ (Nat.le_trans hk (Nat.le_add_right _ _)),live_tail _ _ hk]
  have same (j) (hj : j ≤ 2*h) := tail_period c v (2*h-1) j k hk (by omega)
  exact ⟨dry_congr same, dry_congr fun j hj => (same j hj).symm⟩

theorem flat_pad (f : Flat x k) : pad (x 0) (offset x k) k = x := by
  funext i; unfold pad offset
  split
  · exact (f i (by omega)).symm
  · rw [show k+(i-k)=i by omega]

theorem admits_pad (z : Bits) (hk : 2 ≤ k) (h : Nat) :
    Admits (pad true z k) (k+h) ↔ ∃ (c : Bool) (u v : Bits),
      Live (pad c u k) (k+h) ∧ Live (pad (!c) v k) (k+h) ∧ Same (pulse u v) z h := by
  constructor
  · rintro ⟨x,y,u,v,p⟩
    have diff (i : Nat) (hi : i < k) : x i ≠ y i := by
      have a := p i (by omega)
      rw [pulse,pad,ite_eq_left hi] at a
      intro e; simp [e] at a
    obtain ⟨f,g⟩ := flat_of_pulses u v (by omega) diff
    have a := diff 0 (by omega)
    have op : (!x 0) = y 0 := by revert a; cases x 0 <;> cases y 0 <;> decide
    refine ⟨x 0,offset x k,offset y k,by rw [flat_pad f]; exact u,
      by rw [op,flat_pad g]; exact v,?_⟩
    intro i hi
    have b := p (k+i) (by omega)
    rw [pad,ite_eq_right (by omega),show k+i-k=i by omega] at b
    exact b
  · rintro ⟨c,u,v,f,g,p⟩
    refine ⟨_,_,f,g,?_⟩
    intro i hi
    unfold pulse pad
    by_cases lt : i < k
    · simp [lt]
    · simp only [ite_eq_right lt]; exact p _ (by omega)

/-- An all-length statement. For a fixed h-tick ending, any test using
only the disagreement word 1^k followed by that ending, on the last 2(k+h)
positions, repeats in k from k = 2. The displayed period need not be least. -/
theorem admits_period (z : Bits) (hk : 2 ≤ k) (h : Nat) :
    Admits (pad true z (k+2^(2*h-1))) (k+2^(2*h-1)+h) ↔
    Admits (pad true z k) (k+h) := by
  rw [admits_pad z (Nat.le_trans hk (Nat.le_add_right _ _)),admits_pad z hk]
  simp only [live_period _ _ hk]

/-! A small certificate checker using the kit's packed backwards traversal. -/
noncomputable def dryCheck (v n : Nat) : Bool :=
  let atBit := fun j => (backVecPair v j).1.testBit 0
  (List.range (2*n+1)).all fun j =>
    (List.range (2*n+1)).all fun l =>
      !(decide (j+1+l ≤ 2*n ∧ l%3=1) && !atBit j &&
        (List.range l).all (fun i => atBit (j+1+i)) && !atBit (j+1+l))

theorem check_live (h : Live x (n+1)) : dryCheck (win x (n+1) 0) (n+1) = true := by
  have bit (i : Nat) (hi : i ≤ 2*(n+1)) :
      (backVecPair (win x (n+1) 0) i).1.testBit 0 = row x i :=
    (backVecPair_spec x n 0 i).1 _ (by omega)
  simp only [dryCheck, List.all_eq_true, Bool.not_eq_true', List.mem_range]
  intro j _ l _
  apply Bool.eq_false_iff.mpr
  simp only [Ne, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
  exact h j l a ⟨b,(bit _ (by omega)).symm.trans c,
    fun i hi => (bit _ (by omega)).symm.trans (d i hi),(bit _ a).symm.trans e⟩

noncomputable def rejects (n mask : Nat) : Bool :=
  (List.range (2^n)).all fun x => !(dryCheck x n && dryCheck (x ^^^ mask) n)

theorem rejects_sound (test : rejects (n+1) (win z (n+1) 0) = true) : ¬ Admits z (n+1) := by
  rintro ⟨x,y,u,v,p⟩
  have mix : (win x (n+1) 0 ^^^ win z (n+1) 0) = win y (n+1) 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor,win,win,win,testBit_pack,testBit_pack,testBit_pack]
    by_cases lo : i < n+1
    · simp [lo,←p _ lo,pulse]
    · simp [lo]
  have bad := List.all_eq_true.mp test _ (List.mem_range.mpr (win_lt x (n+1) 0))
  simp [mix, check_live u, check_live v] at bad

theorem no010 : rejects 3 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem no001100 : rejects 6 12 = true := by decide +kernel

/-- The low bit is the first date. 010 excludes a joint miss in six steps
and 001100 does so in twelve. Neither requires periodicity. -/
theorem catch_masks (hd : Recurrence d) (wb : White d b)
    (obs : (a+6 ≤ b ∧ win (pulse (source d b s) (source d b t)) 3 0 = 2) ∨
           (a+12 ≤ b ∧ win (pulse (source d b s) (source d b t)) 6 0 = 12)) :
    Catch d a b s ∨ Catch d a b t := by
  rcases obs with ⟨room,h⟩|⟨room,h⟩
  · apply forced hd wb (n:=3) room
    apply rejects_sound (n:=2)
    exact h.symm ▸ no010
  · apply forced hd wb (n:=6) room
    apply rejects_sound (n:=5)
    exact h.symm ▸ no001100

/-! A discrepancy at depth j ≥ 3 forces *both* pulse values if the pair misses.
The second conclusion uses the two dry readings together. -/
theorem mixed_at (u : Live x n) (v : Live y n) {j : Nat} (lo : 3 ≤ j)
    (hi : j ≤ 2*n) (ne : row x j ≠ row y j) (c : Bool) :
    ∃ i, i < n ∧ pulse x y i = c := by
  apply Classical.byContradiction
  intro bad
  have avoid (i) (hi : i < n) : xor (x i) (y i) ≠ c := fun eq => bad ⟨i,hi,eq⟩
  cases c with
  | true =>
    have f : Same x y n := by
      intro i h
      have p := avoid i h
      revert p; cases x i <;> cases y i <;> decide
    exact ne (row_eq f j hi)
  | false =>
    have f (i) (h : i < n) : x i ≠ y i := by
      intro eq
      have p := avoid i h
      simp [eq] at p
    obtain ⟨h,g⟩ := flat_of_pulses u v (Nat.le_refl _) f
    exact ne ((blank h j lo hi).trans (blank g j lo hi).symm)

theorem pulse_period (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (s i : Nat) :
    pulse (source d b s) (source d b (s+2^e)) (i+2^e) =
    pulse (source d b s) (source d b (s+2^e)) i := by
  have tr (j : Nat) : source d b (s+2^e) j = source d b s (j+2^e) := by
    unfold source; rw [show s+2^e+j=s+(j+2^e) by omega]
  rw [pulse,pulse,tr,tr,show i+2^e+2^e=i+2*2^e by omega,
      (loss_clock hd clocks loss ab s).1]
  exact Bool.xor_comm _ _

private theorem reduce_period {p : Nat} (pos : p > 0) (per : ∀ j, x (j+p) = x j) (i : Nat) :
    ∃ r, r ≤ i ∧ r < p ∧ x r = x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lt : i < p
    · exact ⟨i,Nat.le_refl _,lt,rfl⟩
    obtain ⟨j,u,v,w⟩ := ih (i-p) (by omega)
    exact ⟨j,by omega,v,w.trans ((per (i-p)).symm.trans (by rw [show i-p+p=i by omega]))⟩

/-- On an actual first loss, any simultaneous miss has an agreement AND
a disagreement in the first min(P, floor((b-a-2)/2)) measurements. -/
theorem deadline (hd : Recurrence d) (clocks : PrefixClocks d)
    (he : 1 ≤ e) (loss : FirstLoss d a e) (ab : NextWhite d a b)
    (u : ¬ Catch d a b s) (v : ¬ Catch d a b (s+2^e)) (c : Bool) :
    ∃ i, i < min (2^e) ((b-a-2)/2) ∧ pulse (source d b s) (source d b (s+2^e)) i = c := by
  have wide := firstLoss_gap_ge_21_of_pos hd clocks he loss ab
  have ne : d (a+3) s ≠ d (a+3) (s+2^e) := by
    obtain ⟨_,delay,_⟩ := firstLoss_cascade_and_immediate_catch hd clocks loss ab
    obtain ⟨p,hp,H⟩ := clocks (a+3)
    rw [← H (a+3) (by omega) s (by omega),← H (a+3) (by omega) (s+2^e) (by omega),
        show s+2^e+p=s+p-1+2^e+1 by omega,show s+p=s+p-1+1 by omega]
    -- Both delayed readings use the same previous phase.
    simp only [Nat.add_sub_cancel,delay,loss.flip,Bool.not_not]
    cases d (a+1) (s+p-1) <;> decide
  let n := (b-a-2)/2
  have room : a+2*n ≤ b := by unfold n; omega
  have neq : row (source d b s) (b-(a+3)) ≠ row (source d b (s+2^e)) (b-(a+3)) := by
    rw [read_source hd ab.2.1 _ _ (by omega),read_source hd ab.2.1 _ _ (by omega),
      show b-(b-(a+3))=a+3 by omega]
    exact ne
  obtain ⟨i,hi,h⟩ := mixed_at (n:=n) (miss_dry hd ab.2.1 room u)
    (miss_dry hd ab.2.1 room v) (by omega) (by unfold n; omega) neq c
  obtain ⟨j,l,r,u'⟩ := reduce_period (Nat.two_pow_pos e) (pulse_period hd clocks loss ab s) i
  exact ⟨j,by unfold n at hi; omega,u'.trans h⟩

/-- A conditional hit on the original pair, for unbounded clocks.
In particular, a complementary closing source always suffices. -/
theorem hit_of_constant (hd : Recurrence d) (clocks : PrefixClocks d)
    (he : 1 ≤ e) (loss : FirstLoss d a e) (ab : NextWhite d a b)
    (allSame : ∀ i, i < min (2^e) ((b-a-2)/2) →
      pulse (source d b s) (source d b (s+2^e)) i = c) :
    Catch d a b s ∨ Catch d a b (s+2^e) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi,h⟩ := deadline hd clocks he loss ab (s:=s)
    (fun h => bad (.inl h)) (fun h => bad (.inr h)) (!c)
  rw [allSame i hi] at h
  cases c <;> contradiction
end Ruliology.CellularAutomata.Rule30WhiteMasks

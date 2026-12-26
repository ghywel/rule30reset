import Ruliology.CellularAutomata.Rule30DensityControl
import Ruliology.CellularAutomata.Rule30GapBirthArrival
namespace Rule30ColumnControl
open Ruliology.CellularAutomata Rule30Jen Rule30DensityControl

/-- Sum of `f k, ..., f (k+n-1)`. -/
def sumFrom (f : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | k, n+1 => f k + sumFrom f (k+1) n

theorem sumFrom_last (f : Nat → Int) (k n : Nat) : sumFrom f k (n+1) = sumFrom f k n + f (k+n) := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih =>
    rw [sumFrom, ih (k+1), sumFrom, show k+1+n=k+(n+1) by omega]; omega

theorem sumFrom_split (f : Nat → Int) (k m n : Nat) :
    sumFrom f k (m+n) = sumFrom f k m + sumFrom f (k+m) n := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih => rw [← Nat.add_assoc, sumFrom_last, ih, sumFrom_last, Nat.add_assoc]; omega

theorem sumFrom_congr {f g : Nat → Int} {k n : Nat} (h : ∀ i, k ≤ i → i < k+n → f i = g i) :
    sumFrom f k n = sumFrom g k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [sumFrom, sumFrom, h k (by omega) (by omega), ih fun i a b => h i (by omega) (by omega)]

theorem sumFrom_shift (f : Nat → Int) (k m n : Nat) :
    sumFrom (fun i => f (i+m)) k n = sumFrom f (k+m) n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [sumFrom, sumFrom, ih, show k+1+m=k+m+1 by omega]

theorem sumFrom_add (f g : Nat → Int) (k n : Nat) :
    sumFrom (fun i => f i + g i) k n = sumFrom f k n + sumFrom g k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [sumFrom, ih]; omega

theorem sumFrom_mul (c : Int) (f : Nat → Int) (k n : Nat) :
    sumFrom (fun i => c * f i) k n = c * sumFrom f k n := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih => simp only [sumFrom, ih, Int.mul_add]

theorem sumFrom_le {f g : Nat → Int} {k n : Nat} (h : ∀ i, k ≤ i → i < k+n → f i ≤ g i) :
    sumFrom f k n ≤ sumFrom g k n := by
  induction n generalizing k with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have a := h k (by omega) (by omega)
    have b := ih (k := k+1) fun i a b => h i (by omega) (by omega)
    simp only [sumFrom]; omega

theorem sumFrom_const (c : Int) (k n : Nat) : sumFrom (fun _ => c) k n = n * c := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih => rw [sumFrom, ih]; grind

/-- Exchange of a block sum and a sum over sites. -/
theorem sumFrom_comm (f : Nat → Nat → Int) (k n l m : Nat) :
    sumFrom (fun i => sumFrom (f i) l m) k n = sumFrom (fun t => sumFrom (fun i => f i t) k n) l m := by
  induction n generalizing k with
  | zero => simp only [sumFrom]; rw [sumFrom_const]; simp
  | succ n ih => simp only [sumFrom, ih]; rw [← sumFrom_add]

/-! ### The moving ray -/

def spin (b : Bool) : Int := if b then 1 else -1

theorem spin_abs (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp [spin]
theorem spin_not (b : Bool) : spin (!b) = - spin b := by cases b <;> rfl

/-- The row read in the frame moving one site east a tick. -/
def ray (r : Row) : Nat → Row
  | 0 => r
  | i+1 => fun j => rule (ray r i j) (ray r i (j+1)) (ray r i (j+2))

def hit (r : Row) (i : Nat) : Int := spin (ray r i 0)

theorem ray_congr {r s : Row} (i m : Nat) (h : ∀ j, j ≤ 2*i+m → r j = s j) : ray r i m = ray s i m := by
  induction i generalizing m with
  | zero => exact h m (by omega)
  | succ i ih =>
    simp only [ray]
    rw [ih m fun j a => h j (by omega), ih (m+1) fun j a => h j (by omega), ih (m+2) fun j a => h j (by omega)]

theorem ray_flip {r s : Row} (h0 : r 0 = !s 0) (h : ∀ j, r (j+1) = s (j+1)) (i : Nat) :
    ray r i 0 = (!ray s i 0) ∧ ∀ j, ray r i (j+1) = ray s i (j+1) := by
  induction i with
  | zero => exact ⟨h0, h⟩
  | succ i ih =>
    constructor
    · simp only [ray]; rw [ih.1, ih.2 0, ih.2 1]; simp [rule]
    · intro j; simp only [ray]; rw [ih.2 j, ih.2 (j+1), ih.2 (j+2)]

theorem hit_next_not (r : Row) (i : Nat) : hit (next r false) i = - hit (next r true) i := by
  have := (ray_flip (r := next r false) (s := next r true) rfl (fun _ => rfl) i).1
  simp only [hit, this, spin_not]

theorem ray_stream {s : Nat → Row} (phys : ∀ t, OpenStep (s t) (s (t+1))) (t i j : Nat) :
    s (t+i) (i+j) = ray (s t) i j := by
  induction i generalizing j with
  | zero => simp [ray]
  | succ i ih =>
    rw [← Nat.add_assoc, show i+1+j=(i+j)+1 by omega, phys (t+i) (i+j), ih j,
      show i+j+1=i+(j+1) by omega, ih, show i+j+2=i+(j+2) by omega, ih]; rfl

/-- A black cell at the source and one more at distance `2m`. -/
def probe (m : Nat) : Row := fun j => decide (j = 0) || decide (j = 2*m)

theorem ray_probe (m : Nat) : ∀ i, i ≤ m → (i < m → ray (probe m) i 0 = true) ∧
    (∀ j, 1 ≤ j → j < 2*(m-i) → ray (probe m) i j = false) ∧
    (i < m → ray (probe m) i (2*(m-i)) = true) ∧ (0 < m → i = m → ray (probe m) i 0 = false) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => by simp [ray, probe], fun j a b => ?_, fun _ => by simp [ray, probe], fun a b => by omega⟩
    simp [ray, probe]; omega
  | succ i ih =>
    intro hi
    obtain ⟨a, b, c, _⟩ := ih (by omega)
    have a := a (by omega); have c := c (by omega)
    refine ⟨fun h => ?_, fun j l u => ?_, fun h => ?_, fun _ h => ?_⟩
    · simp only [ray]; rw [a, b 1 (by omega) (by omega), b 2 (by omega) (by omega)]; rfl
    · simp only [ray]; rw [b j l (by omega), b (j+1) (by omega) (by omega), b (j+2) (by omega) (by omega)]; rfl
    · simp only [ray]
      rw [b _ (by omega) (by omega), b (2*(m-(i+1))+1) (by omega) (by omega),
        show 2*(m-(i+1))+2 = 2*(m-i) by omega, c]; rfl
    · simp only [ray]
      rw [a, b 1 (by omega) (by omega), show 0+2 = 2*(m-i) by omega, c]; rfl

theorem ray_probe_zero (i : Nat) : ray (probe 0) i 0 = true ∧ ∀ j, ray (probe 0) i (j+1) = false := by
  induction i with
  | zero => simp [ray, probe]
  | succ i ih => exact ⟨by simp only [ray]; rw [ih.1, ih.2 0, ih.2 1]; rfl,
      fun j => by simp only [ray]; rw [ih.2 j, ih.2 (j+1), ih.2 (j+2)]; rfl⟩

theorem hit_zero (i : Nat) : hit (probe 0) i = 1 := by simp [hit, (ray_probe_zero i).1, spin]
theorem hit_before {m i : Nat} (h : i < m) : hit (probe m) i = 1 := by
  simp [hit, (ray_probe m i (by omega)).1 h, spin]
theorem hit_at {m : Nat} (h : 0 < m) : hit (probe m) m = -1 := by
  simp [hit, (ray_probe m m (Nat.le_refl _)).2.2.2 h rfl, spin]

/-! ### The probes see every error vector -/

def dot (w : Nat) (e : Nat → Int) (r : Row) : Int := sumFrom (fun i => e i * hit r i) 0 w
def mass (w : Nat) (e : Nat → Int) : Int := sumFrom (fun i => ((e i).natAbs : Int)) 0 w

theorem tail_bound (e : Nat → Int) (r : Row) (k n : Nat) :
    -(2 * sumFrom (fun i => ((e i).natAbs : Int)) k n) ≤ sumFrom (fun i => e i * (1 - hit r i)) k n ∧
    sumFrom (fun i => e i * (1 - hit r i)) k n ≤ 2 * sumFrom (fun i => ((e i).natAbs : Int)) k n := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih =>
    have := ih (k+1)
    simp only [sumFrom]
    rcases spin_abs (ray r k 0) with h | h <;> rw [show hit r k = _ from h] <;> omega

theorem mass_tail {w : Nat} {e : Nat → Int} {M : Int} (hM : ∀ m, m < w → ((dot w e (probe m)).natAbs : Int) ≤ M) :
    ∀ n k, k + n = w → sumFrom (fun i => ((e i).natAbs : Int)) k n ≤ (2^n - 1) * M := by
  intro n
  induction n with
  | zero => intro k _; simp [sumFrom]
  | succ n ih =>
    intro k hk
    have tail := ih (k+1) (by omega)
    have b0 := hM 0 (by omega); have bk := hM k (by omega)
    have key : ((e k).natAbs : Int) ≤ M + sumFrom (fun i => ((e i).natAbs : Int)) (k+1) n := by
      have d0 : dot w e (probe 0) = sumFrom e 0 w := by
        unfold dot; exact sumFrom_congr fun i _ _ => by rw [hit_zero, Int.mul_one]
      by_cases k0 : k = 0
      · subst k0
        have : sumFrom e 0 w = e 0 + sumFrom e 1 n := by rw [show w = n+1 by omega]; rfl
        have lo : -(sumFrom (fun i => ((e i).natAbs : Int)) 1 n) ≤ sumFrom e 1 n := by
          rw [← Int.neg_one_mul, ← sumFrom_mul]; exact sumFrom_le fun i _ _ => by omega
        have hi : sumFrom e 1 n ≤ sumFrom (fun i => ((e i).natAbs : Int)) 1 n := sumFrom_le fun i _ _ => by omega
        simp only [Nat.zero_add] at *
        omega
      · have diff : dot w e (probe 0) - dot w e (probe k) = 2 * e k +
            sumFrom (fun i => e i * (1 - hit (probe k) i)) (k+1) n := by
          have whole : dot w e (probe 0) - dot w e (probe k) =
              sumFrom (fun i => e i * (1 - hit (probe k) i)) 0 w := by
            have := sumFrom_add (fun i => e i * (1 - hit (probe k) i)) (fun i => e i * hit (probe k) i) 0 w
            rw [d0]; unfold dot
            have same : sumFrom (fun i => e i * (1 - hit (probe k) i) + e i * hit (probe k) i) 0 w = sumFrom e 0 w :=
              sumFrom_congr fun i _ _ => by grind
            omega
          rw [whole, ← hk, sumFrom_split]
          have pre : sumFrom (fun i => e i * (1 - hit (probe k) i)) 0 k = 0 := by
            rw [sumFrom_congr (g := fun _ => 0) fun i _ b => by rw [hit_before (by omega)]; simp, sumFrom_const]; simp
          rw [pre, sumFrom, Nat.zero_add, hit_at (by omega)]; omega
        have := tail_bound e (probe k) (k+1) n
        omega
    rw [sumFrom, Int.pow_succ]
    grind

theorem exists_max (f : Nat → Int) (w : Nat) (hw : 0 < w) : ∃ m, m < w ∧ ∀ i, i < w → f i ≤ f m := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : w = 0
    · subst h; exact ⟨0, by omega, fun i hi => by rw [show i=0 by omega]; exact Int.le_refl _⟩
    · obtain ⟨m, hm, top⟩ := ih (by omega)
      by_cases c : f w ≤ f m
      · exact ⟨m, by omega, fun i hi => by
          by_cases e : i = w
          · subst e; exact c
          · exact top i (by omega)⟩
      · exact ⟨w, by omega, fun i hi => by
          by_cases e : i = w
          · subst e; exact Int.le_refl _
          · have := top i (by omega); omega⟩

theorem probe_sees (w : Nat) (hw : 0 < w) (e : Nat → Int) :
    ∃ m, m < w ∧ mass w e ≤ 2^w * ((dot w e (probe m)).natAbs : Int) := by
  obtain ⟨m, hm, top⟩ := exists_max (fun m => ((dot w e (probe m)).natAbs : Int)) w hw
  refine ⟨m, hm, ?_⟩
  have := mass_tail top w 0 (by omega)
  unfold mass
  have : (0:Int) ≤ ((dot w e (probe m)).natAbs : Int) := by omega
  grind


/-! ### One block of `2w-1` fresh bits -/

/-- Rows driven by the fresh bits `c 0, c 1, ...`. -/
def drive (r : Row) (c : Nat → Bool) : Nat → Row
  | 0 => r
  | t+1 => next (drive r c t) (c t)

def score (w : Nat) (e : Nat → Int) (r : Row) (c : Nat → Bool) (n : Nat) : Int :=
  sumFrom (fun t => dot w e (drive r c (t+1))) 0 n

/-- `2^k` times the average, over `k` free bits, of the best score of the bit after them. -/
def total (w : Nat) (e : Nat → Int) : Nat → Row → Int
  | 0, r => -((dot w e (next r true)).natAbs : Int)
  | k+1, r => total w e k (next r false) + total w e k (next r true)

theorem dot_not (w : Nat) (e : Nat → Int) (r : Row) : dot w e (next r false) = - dot w e (next r true) := by
  unfold dot
  rw [← Int.neg_one_mul, ← sumFrom_mul]
  exact sumFrom_congr fun i _ _ => by rw [hit_next_not]; grind

def cons (b : Bool) (c : Nat → Bool) : Nat → Bool
  | 0 => b
  | t+1 => c t

theorem drive_cons (r : Row) (b : Bool) (c : Nat → Bool) (t : Nat) :
    drive r (cons b c) (t+1) = drive (next r b) c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [drive, ih]; rfl

theorem score_cons (w : Nat) (e : Nat → Int) (r : Row) (b : Bool) (c : Nat → Bool) (n : Nat) :
    score w e r (cons b c) (n+1) = dot w e (next r b) + score w e (next r b) c n := by
  unfold score
  rw [sumFrom]
  congr 1
  rw [← sumFrom_shift _ 0 1 n]
  exact sumFrom_congr fun t _ _ => by rw [drive_cons]

/-- Some string does at least as well as the average. -/
theorem average (w : Nat) (e : Nat → Int) : ∀ k r, ∃ c, 2^k * score w e r c (k+1) ≤ total w e k r := by
  intro k
  induction k with
  | zero =>
    intro r
    have d := dot_not w e r
    by_cases h : dot w e (next r true) ≤ 0
    · refine ⟨fun _ => true, ?_⟩
      simp only [score, sumFrom, drive, total]; omega
    · refine ⟨fun _ => false, ?_⟩
      simp only [score, sumFrom, drive, total]; omega
  | succ k ih =>
    intro r
    obtain ⟨c0, h0⟩ := ih (next r false)
    obtain ⟨c1, h1⟩ := ih (next r true)
    have d := dot_not w e r
    have s0 := score_cons w e r false c0 (k+1)
    have s1 := score_cons w e r true c1 (k+1)
    have p : (0:Int) < 2^k := Int.pow_pos (by decide)
    have add : 2^k * score w e r (cons false c0) (k+2) + 2^k * score w e r (cons true c1) (k+2) ≤
        total w e (k+1) r := by
      rw [s0, s1, d, total]; grind
    by_cases h : 2^k * score w e r (cons false c0) (k+2) ≤ 2^k * score w e r (cons true c1) (k+2)
    · exact ⟨cons false c0, by
        change _ * score w e r _ (k+2) ≤ _
        rw [Int.pow_succ, show (2:Int)^k*2 = 2*2^k by omega, Int.mul_assoc]; omega⟩
    · exact ⟨cons true c1, by
        change _ * score w e r _ (k+2) ≤ _
        rw [Int.pow_succ, show (2:Int)^k*2 = 2*2^k by omega, Int.mul_assoc]; omega⟩

theorem total_nonpos (w : Nat) (e : Nat → Int) : ∀ k r, total w e k r ≤ 0 := by
  intro k
  induction k with
  | zero => intro r; simp only [total]; omega
  | succ k ih => intro r; have := ih (next r false); have := ih (next r true); simp only [total]; omega

theorem open_next {r z : Row} (h : OpenStep r z) : z = next r (z 0) := by
  funext j; cases j with
  | zero => rfl
  | succ j => exact h j

theorem reach_front {k : Nat} {r v : Row} (h : Reach (k+1) r v) : ∃ z, OpenStep r z ∧ Reach k z v := by
  induction k generalizing v with
  | zero => cases h with | succ a b => cases a; exact ⟨v, b, .zero _⟩
  | succ k ih => cases h with
    | succ a b => obtain ⟨z, s, t⟩ := ih a; exact ⟨z, s, .succ t b⟩

theorem total_reach (w : Nat) (e : Nat → Int) : ∀ k r u, Reach k r u →
    total w e k r ≤ -((dot w e (next u true)).natAbs : Int) := by
  intro k
  induction k with
  | zero => intro r u h; cases h; exact Int.le_refl _
  | succ k ih =>
    intro r u h
    obtain ⟨z, s, t⟩ := reach_front h
    have a := ih z u t
    have b := total_nonpos w e k (next r false)
    have c := total_nonpos w e k (next r true)
    rw [open_next s] at a
    simp only [total]
    cases h0 : z 0 <;> rw [h0] at a <;> omega

/-- From any row, `2w-1` fresh bits move the hits against any error vector by a fixed share of its size. -/
theorem block (w : Nat) (hw : 0 < w) (e : Nat → Int) (r : Row) :
    ∃ c, 8^w * score w e r c (2*w-1) ≤ -(4 * mass w e) := by
  obtain ⟨m, hm, sees⟩ := probe_sees w hw e
  obtain ⟨v, path, fit⟩ := steer_prefix r (probe m) (2*w-1)
  obtain ⟨k, hk⟩ : ∃ k, 2*w-1 = k+1 := ⟨2*w-2, by omega⟩
  rw [hk] at path
  obtain ⟨u, before, last⟩ : ∃ u, Reach k r u ∧ OpenStep u v := by
    cases path with | succ a b => exact ⟨_, a, b⟩
  have same : dot w e v = dot w e (probe m) := by
    unfold dot
    exact sumFrom_congr fun i _ b => by
      rw [show hit v i = hit (probe m) i from congrArg spin (ray_congr i 0 fun j a => fit j (by omega))]
  have size : ((dot w e (next u true)).natAbs : Int) = ((dot w e (probe m)).natAbs : Int) := by
    rw [← same, open_next last]
    cases v 0
    · rw [dot_not]; omega
    · rfl
  obtain ⟨c, hc⟩ := average w e k r
  refine ⟨c, ?_⟩
  have low := total_reach w e k r u before
  rw [size] at low
  rw [hk]
  have pw : (8:Int)^w = 4 * (2^w * 2^k) := by
    rw [← Int.pow_add, show w+k = 3*w-2 by omega]
    obtain ⟨n, rfl⟩ : ∃ n, w = n+1 := ⟨w-1, by omega⟩
    rw [show 3*(n+1)-2 = 3*n+1 by omega, Int.pow_succ, Int.pow_succ, Int.pow_mul]
    have : ((2:Int)^3) = 8 := by decide
    rw [this]; omega
  have p : (0:Int) ≤ 2^w := Int.le_of_lt (Int.pow_pos (by decide))
  have step := Int.mul_le_mul_of_nonneg_left (Int.le_trans hc low) p
  rw [pw, Int.mul_assoc, Int.mul_assoc]
  have neg : (2:Int)^w * -((dot w e (probe m)).natAbs : Int) = -(2^w * ((dot w e (probe m)).natAbs : Int)) := by
    exact Int.mul_neg _ _
  rw [neg] at step
  omega


/-! ### The energy of the error vector -/

theorem abs_sum {f : Nat → Int} {c : Int} {k n : Nat} (h : ∀ i, k ≤ i → i < k+n → -c ≤ f i ∧ f i ≤ c) :
    -(n*c) ≤ sumFrom f k n ∧ sumFrom f k n ≤ n*c := by
  constructor
  · have := sumFrom_le (f := fun _ => -c) (g := f) (k := k) (n := n) fun i a b => (h i a b).1
    rw [sumFrom_const, Int.mul_neg] at this; exact this
  · have := sumFrom_le (f := f) (g := fun _ => c) (k := k) (n := n) fun i a b => (h i a b).2
    rw [sumFrom_const] at this; exact this

def energy (w : Nat) (e : Nat → Int) : Int := sumFrom (fun i => e i * e i) 0 w

theorem mass_nonneg (e : Nat → Int) (k n : Nat) : 0 ≤ sumFrom (fun i => ((e i).natAbs : Int)) k n := by
  have := sumFrom_le (f := fun _ => 0) (g := fun i => ((e i).natAbs : Int)) (k := k) (n := n) fun i _ _ => by omega
  rw [sumFrom_const] at this; omega

theorem square_abs (a : Int) : a*a = (a.natAbs : Int) * a.natAbs := (Int.natAbs_mul_self (a := a)).symm

theorem energy_le_mass (e : Nat → Int) (k n : Nat) : sumFrom (fun i => e i * e i) k n ≤
    sumFrom (fun i => ((e i).natAbs : Int)) k n * sumFrom (fun i => ((e i).natAbs : Int)) k n := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih =>
    have a := ih (k+1)
    have m := mass_nonneg e (k+1) n
    have z : (0:Int) ≤ ((e k).natAbs : Int) := by omega
    have c := Int.mul_nonneg z m
    simp only [sumFrom]; rw [square_abs (e k)]; grind

theorem term_le_energy {w i : Nat} (e : Nat → Int) (hi : i < w) : e i * e i ≤ energy w e := by
  unfold energy
  rw [show w = i + (1 + (w-i-1)) by omega, sumFrom_split, sumFrom_split]
  have pos (k n : Nat) : 0 ≤ sumFrom (fun i => e i * e i) k n := by
    have := sumFrom_le (f := fun _ => 0) (g := fun i => e i * e i) (k := k) (n := n) fun i _ _ => by
      rw [square_abs]; exact Int.mul_nonneg (by omega) (by omega)
    rw [sumFrom_const] at this; omega
  have a := pos 0 i; have b := pos (0+i+1) (w-i-1)
  simp only [sumFrom, Nat.zero_add] at *; omega

theorem abs_of_square {a c : Int} (hc : 0 ≤ c) (h : a*a ≤ c*c) : -c ≤ a ∧ a ≤ c := by
  constructor
  · by_cases k : -c ≤ a
    · exact k
    · have : (c+1)*(c+1) ≤ (-a)*(-a) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      grind
  · by_cases k : a ≤ c
    · exact k
    · have : (c+1)*(c+1) ≤ a*a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      grind

/-- Half of the cap: below this mass the energy is bounded outright, above it a block cannot raise it. -/
def core (w : Nat) : Int := w * ((2*w-1 : Nat) * (2*w-1 : Nat)) * 8^w
def cap (w : Nat) : Int := core w + 2 * (w * (2*w-1 : Nat))

theorem energy_step {w : Nat} (hw : 0 < w) {q : Int} (hq : 0 < q) {e X B : Nat → Int}
    (hX : ∀ i, i < w → -((2*w-1 : Nat) : Int) ≤ X i ∧ X i ≤ (2*w-1 : Nat))
    (hB : ∀ i, i < w → -(((2*w-1 : Nat) : Int) * q) ≤ B i ∧ B i ≤ (2*w-1 : Nat) * q)
    (small : ∀ i, i < w → -(2*q) ≤ 8^w * B i ∧ 8^w * B i ≤ 2*q)
    (gain : 8^w * sumFrom (fun i => e i * X i) 0 w ≤ -(4 * mass w e))
    (old : energy w e ≤ (cap w * q) * (cap w * q)) :
    energy w (fun i => e i + q * X i - B i) ≤ (cap w * q) * (cap w * q) := by
  generalize hD : ((2*w-1 : Nat) : Int) = D at *
  have Dpos : 0 < D := by omega
  have hP : (0:Int) < 8^w := Int.pow_pos (by decide)
  have expand : energy w (fun i => e i + q * X i - B i) = energy w e + 2*q*sumFrom (fun i => e i * X i) 0 w
      + (-2)*sumFrom (fun i => e i * B i) 0 w + energy w (fun i => q * X i - B i) := by
    unfold energy
    rw [← sumFrom_mul, ← sumFrom_mul, ← sumFrom_add, ← sumFrom_add, ← sumFrom_add]
    exact sumFrom_congr fun i _ _ => by grind
  have noise : energy w (fun i => q * X i - B i) ≤ w * ((2*D*q)*(2*D*q)) := by
    unfold energy; rw [← sumFrom_const _ 0 w]
    refine sumFrom_le fun i _ b => ?_
    have x := hX i (by omega); have y := hB i (by omega)
    have u := Int.mul_le_mul_of_nonneg_left x.2 (Int.le_of_lt hq)
    have l := Int.mul_le_mul_of_nonneg_left x.1 (Int.le_of_lt hq)
    have r : -(2*D*q) ≤ q * X i - B i ∧ q * X i - B i ≤ 2*D*q := by grind
    change (q * X i - B i) * (q * X i - B i) ≤ _
    generalize q * X i - B i = z at r ⊢
    have := Int.mul_nonneg (show 0 ≤ 2*D*q - z by omega) (show 0 ≤ 2*D*q + z by omega)
    grind
  have drift : -(2*q*mass w e) ≤ 8^w * sumFrom (fun i => e i * B i) 0 w := by
    unfold mass
    rw [← sumFrom_mul (8^w), ← Int.neg_mul, ← sumFrom_mul (-(2*q))]
    refine sumFrom_le fun i _ b => ?_
    have y := small i (by omega)
    rw [show 8^w * (e i * B i) = e i * (8^w * B i) by grind]
    generalize 8^w * B i = z at y ⊢
    rcases Int.le_total 0 (e i) with s | s
    · have := Int.mul_le_mul_of_nonneg_left y.1 s
      rw [show ((e i).natAbs : Int) = e i by omega]; grind
    · have := Int.mul_nonneg (show 0 ≤ -e i by omega) (show 0 ≤ 2*q - z by omega)
      rw [show ((e i).natAbs : Int) = -e i by omega]; grind
  have mpos : 0 ≤ mass w e := mass_nonneg e 0 w
  have cpos : 0 ≤ core w := by unfold core; rw [hD]; exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
  have wD : 0 ≤ (w:Int) * D := Int.mul_nonneg (by omega) (by omega)
  have capped : 0 ≤ cap w := by unfold cap; rw [hD]; omega
  have new : 8^w * energy w (fun i => e i + q * X i - B i) ≤
      8^w * energy w e - 4*q*mass w e + 4*q*(core w * q) := by
    have g := Int.mul_le_mul_of_nonneg_left gain (show 0 ≤ 2*q by omega)
    have n := Int.mul_le_mul_of_nonneg_left noise (Int.le_of_lt hP)
    rw [expand]; unfold core; rw [hD]; grind
  by_cases big : core w * q ≤ mass w e
  · have := Int.mul_le_mul_of_nonneg_left big (show 0 ≤ 4*q by omega)
    have le : 8^w * energy w (fun i => e i + q * X i - B i) ≤ 8^w * energy w e := by omega
    exact Int.le_trans (Int.le_of_mul_le_mul_left le hP) old
  · have sq : energy w e ≤ (core w * q) * (core w * q) :=
      Int.le_trans (energy_le_mass e 0 w) (Int.mul_le_mul (by unfold mass at big; omega) (by unfold mass at big; omega) mpos (by unfold mass at *; omega))
    have g : 2*q*sumFrom (fun i => e i * X i) 0 w + (-2)*sumFrom (fun i => e i * B i) 0 w ≤ 0 := by
      have a := Int.mul_le_mul_of_nonneg_left gain (show 0 ≤ 2*q by omega)
      have qm := Int.mul_nonneg (Int.le_of_lt hq) mpos
      have : 8^w * (2*q*sumFrom (fun i => e i * X i) 0 w + (-2)*sumFrom (fun i => e i * B i) 0 w) ≤ 8^w * 0 := by grind
      exact Int.le_of_mul_le_mul_left this hP
    have fin : (core w * q) * (core w * q) + w * ((2*D*q)*(2*D*q)) ≤ (cap w * q) * (cap w * q) := by
      unfold cap; rw [hD]
      have qq := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq)
      have a := Int.mul_nonneg (Int.mul_nonneg cpos wD) qq
      have ww := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ w by omega) (show (0:Int) ≤ w-1 by omega)) (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt Dpos) (Int.le_of_lt Dpos)) qq)
      grind
    rw [expand]; omega


/-! ### The controlled stream -/

noncomputable def pick (w : Nat) (hw : 0 < w) (e : Nat → Int) (r : Row) : Nat → Bool :=
  Classical.choose (block w hw e r)

/-- The row and the scaled error at the start of block `n`. -/
noncomputable def state (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat → Int) (r : Row) :
    Nat → Row × (Nat → Int)
  | 0 => (r, fun _ => 0)
  | n+1 =>
    let z := state w hw q P r n
    let c := pick w hw z.2 z.1
    (drive z.1 c (2*w-1), fun i => z.2 i + q * sumFrom (fun t => hit (drive z.1 c (t+1)) i) 0 (2*w-1)
      - sumFrom (P i) (n*(2*w-1)+1) (2*w-1))

noncomputable def stream (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat → Int) (r : Row) (v : Nat) : Row :=
  let z := state w hw q P r (v/(2*w-1))
  drive z.1 (pick w hw z.2 z.1) (v%(2*w-1))

section
variable {w : Nat} {hw : 0 < w} {q : Int} {P : Nat → Nat → Int} {r : Row}

theorem stream_at (n t : Nat) (ht : t ≤ 2*w-1) : stream w hw q P r (n*(2*w-1)+t) =
    drive (state w hw q P r n).1 (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) t := by
  unfold stream
  by_cases h : t = 2*w-1
  · subst h
    rw [show n*(2*w-1)+(2*w-1) = (n+1)*(2*w-1) from (Nat.succ_mul n _).symm, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    rfl
  · rw [Nat.mul_comm n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]; rfl

theorem stream_open (v : Nat) : OpenStep (stream w hw q P r v) (stream w hw q P r (v+1)) := by
  have d := Nat.div_add_mod v (2*w-1)
  have m := Nat.mod_lt v (show 2*w-1 > 0 by omega)
  rw [Nat.mul_comm] at d
  have a := stream_at (hw := hw) (q := q) (P := P) (r := r) (v/(2*w-1)) (v%(2*w-1)) (by omega)
  have b := stream_at (hw := hw) (q := q) (P := P) (r := r) (v/(2*w-1)) (v%(2*w-1)+1) (by omega)
  rw [d] at a; rw [← Nat.add_assoc, d] at b
  rw [a, b]; exact fun _ => rfl

noncomputable def err (w : Nat) (hw : 0 < w) (q : Int) (P : Nat → Nat → Int) (r : Row) (v i : Nat) : Int :=
  q * sumFrom (fun t => hit (stream w hw q P r t) i) 1 v - sumFrom (P i) 1 v

theorem err_add (v t i : Nat) : err w hw q P r (v+t) i = err w hw q P r v i +
    (q * sumFrom (fun t => hit (stream w hw q P r t) i) (1+v) t - sumFrom (P i) (1+v) t) := by
  unfold err; rw [sumFrom_split, sumFrom_split, Int.mul_add]; omega

theorem state_err (n i : Nat) : (state w hw q P r n).2 i = err w hw q P r (n*(2*w-1)) i := by
  induction n with
  | zero => simp [state, err, sumFrom]
  | succ n ih =>
    rw [Nat.succ_mul, err_add, ← ih]
    have same : sumFrom (fun t => hit (stream w hw q P r t) i) (1+n*(2*w-1)) (2*w-1) =
        sumFrom (fun t => hit (drive (state w hw q P r n).1
          (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (t+1)) i) 0 (2*w-1) := by
      rw [← Nat.zero_add (1+n*(2*w-1)), ← sumFrom_shift]
      exact sumFrom_congr fun t _ b => by
        rw [show t+(1+n*(2*w-1)) = n*(2*w-1)+(t+1) by omega, stream_at _ _ (by omega)]
    rw [same, Nat.add_comm 1]; simp only [state]; omega

theorem hit_range (r : Row) (i : Nat) : -1 ≤ hit r i ∧ hit r i ≤ 1 := by
  have := spin_abs (ray r i 0); unfold hit; omega

theorem power_gap (w : Nat) : 2*w-1 ≤ 2*2^w := by
  have := Nat.lt_two_pow_self (n := w); omega

theorem state_energy (hq : 0 < q) (room : ∀ i v, i < w → -q ≤ 16^w * P i v ∧ 16^w * P i v ≤ q) (n : Nat) :
    energy w (state w hw q P r n).2 ≤ (cap w * q) * (cap w * q) := by
  have weak : ∀ i v, i < w → -q ≤ P i v ∧ P i v ≤ q := by
    intro i v hi
    have h := room i v hi
    have p : (1:Int) ≤ 16^w := Int.pow_pos (by decide)
    generalize (16:Int)^w = Z at *
    constructor
    · by_cases k : 0 ≤ P i v
      · omega
      · have := Int.mul_nonneg (show 0 ≤ Z-1 by omega) (show 0 ≤ -P i v by omega); grind
    · by_cases k : P i v ≤ 0
      · omega
      · have := Int.mul_nonneg (show 0 ≤ Z-1 by omega) (show 0 ≤ P i v by omega); grind
  induction n with
  | zero =>
    have z : energy w (state w hw q P r 0).2 = 0 := by simp [energy, state, sumFrom_const]
    rw [z, square_abs]; exact Int.mul_nonneg (by omega) (by omega)
  | succ n ih =>
    have gain := Classical.choose_spec (block w hw (state w hw q P r n).2 (state w hw q P r n).1)
    refine energy_step hw hq (fun i _ => ?_) (fun i hi => ?_) (fun i hi => ?_) ?_ ih
    · have := abs_sum (k := 0) (n := 2*w-1) (c := 1) fun t _ _ =>
        hit_range (drive (state w hw q P r n).1 (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (t+1)) i
      rwa [Int.mul_one] at this
    · exact abs_sum fun t _ _ => weak i t hi
    · have big := abs_sum (f := fun v => 16^w * P i v) (k := n*(2*w-1)+1) (n := 2*w-1) fun v _ _ => room i v hi
      rw [sumFrom_mul] at big
      have two : (0:Int) < 2^w := Int.pow_pos (by decide)
      have eq : (16:Int)^w = 2^w * 8^w := by rw [← Int.mul_pow]; rfl
      have d : ((2*w-1 : Nat) : Int) ≤ 2 * 2^w := by have := power_gap w; exact_mod_cast this
      have d := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt hq)
      rw [eq] at big
      constructor
      · exact Int.le_of_mul_le_mul_left (a := 2^w) (by grind) two
      · exact Int.le_of_mul_le_mul_left (a := 2^w) (by grind) two
    · have swap : sumFrom (fun i => (state w hw q P r n).2 i * sumFrom (fun t => hit (drive (state w hw q P r n).1
          (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (t+1)) i) 0 (2*w-1)) 0 w =
          score w (state w hw q P r n).2 (state w hw q P r n).1
            (pick w hw (state w hw q P r n).2 (state w hw q P r n).1) (2*w-1) := by
        unfold score dot; rw [← sumFrom_comm]
        exact sumFrom_congr fun i _ _ => (sumFrom_mul _ _ _ _).symm
      rw [swap]; exact gain

theorem err_bound (hq : 0 < q) (room : ∀ i v, i < w → -q ≤ 16^w * P i v ∧ 16^w * P i v ≤ q)
    (weak : ∀ i v, i < w → -q ≤ P i v ∧ P i v ≤ q) {i : Nat} (hi : i < w) (v : Nat) :
    -((cap w + 4*w) * q) ≤ err w hw q P r v i ∧ err w hw q P r v i ≤ (cap w + 4*w) * q := by
  have d := Nat.div_add_mod v (2*w-1)
  have m := Nat.mod_lt v (show 2*w-1 > 0 by omega)
  generalize v/(2*w-1) = n at d; generalize v%(2*w-1) = t at d m
  subst d
  rw [Nat.mul_comm, err_add, ← state_err]
  have c0 : 0 ≤ cap w := by
    unfold cap core
    have : (0:Int) ≤ 8^w := Int.le_of_lt (Int.pow_pos (by decide))
    exact Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) this)
      (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
  have s := abs_of_square (Int.mul_nonneg c0 (Int.le_of_lt hq))
    (Int.le_trans (term_le_energy (state w hw q P r n).2 hi) (state_energy hq room n))
  have a := abs_sum (k := 1+n*(2*w-1)) (n := t) (c := 1) fun t _ _ => hit_range (stream w hw q P r t) i
  have b := abs_sum (k := 1+n*(2*w-1)) (n := t) (c := q) fun t _ _ => weak i t hi
  have a1 := Int.mul_le_mul_of_nonneg_left a.1 (Int.le_of_lt hq)
  have a2 := Int.mul_le_mul_of_nonneg_left a.2 (Int.le_of_lt hq)
  have tw := Int.mul_le_mul_of_nonneg_right (show (t:Int) ≤ 2*w by omega) (Int.le_of_lt hq)
  constructor <;> grind

end

/-- **Finite-neighbourhood control.** For every width `w` one constant `K` serves every right half and every
schedule of small targets: some history has that right half, and in each of `w` consecutive columns the spin
sum stays within `K` of the running sum of its targets, at every tick. -/
theorem control (w : Nat) (hw : 0 < w) : ∃ K : Int, ∀ (R : Int → Bool) (q : Int) (p : Nat → Nat → Int), 0 < q →
    (∀ i t, i < w → -q ≤ 16^w * p i t ∧ 16^w * p i t ≤ q) →
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ i, i < w → ∀ n,
      -(K*q) ≤ q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) 0 n - sumFrom (p i) 0 n ∧
      q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) 0 n - sumFrom (p i) 0 n ≤ K*q := by
  refine ⟨cap w + 6*w, fun R q p hq room => ?_⟩
  have weak : ∀ i v, i < w → -q ≤ p i v ∧ p i v ≤ q := by
    intro i v hi
    have h := room i v hi
    have p1 : (1:Int) ≤ 16^w := Int.pow_pos (by decide)
    generalize (16:Int)^w = Z at *
    constructor
    · by_cases k : 0 ≤ p i v
      · omega
      · have := Int.mul_nonneg (show 0 ≤ Z-1 by omega) (show 0 ≤ -p i v by omega); grind
    · by_cases k : p i v ≤ 0
      · omega
      · have := Int.mul_nonneg (show 0 ≤ Z-1 by omega) (show 0 ≤ p i v by omega); grind
  let P (i v : Nat) := p i (v+i)
  let s := stream w hw q P (fun j => R j)
  obtain ⟨x, hx⟩ := realize_stream s stream_open
  refine ⟨x, fun j hj => ?_, fun i hi n => ?_⟩
  · have := hx 0 j.toNat
    rw [show ((j.toNat : Nat) : Int) = j by omega] at this
    simpa [Rule30Realization.evol, s, stream, state, drive, show ((j.toNat : Nat) : Int) = j by omega] using this
  have near (k m : Nat) (hm : m ≤ w) :
      -(2*w*q) ≤ q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) k m - sumFrom (p i) k m ∧
      q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) k m - sumFrom (p i) k m ≤ 2*w*q := by
    have a := abs_sum (k := k) (n := m) (c := 1) fun t _ _ => show -1 ≤ spin (Rule30Realization.evol x t i) ∧ _ by
      have := spin_abs (Rule30Realization.evol x t i); omega
    have b := abs_sum (k := k) (n := m) (c := q) fun t _ _ => weak i t hi
    have a1 := Int.mul_le_mul_of_nonneg_left a.1 (Int.le_of_lt hq)
    have a2 := Int.mul_le_mul_of_nonneg_left a.2 (Int.le_of_lt hq)
    have tw := Int.mul_le_mul_of_nonneg_right (show (m:Int) ≤ w by omega) (Int.le_of_lt hq)
    constructor <;> grind
  have c0 : 0 ≤ (cap w + 4*w) * q := by
    have := err_bound (hw := hw) (r := fun j => R j) (P := P) hq (fun i v h => room i (v+i) h) (fun i v h => weak i (v+i) h) hi 0
    omega
  by_cases h : n ≤ i
  · have := near 0 n (by omega)
    constructor <;> grind
  · obtain ⟨m, rfl⟩ : ∃ m, n = (i+1)+m := ⟨n-(i+1), by omega⟩
    have a := near 0 (i+1) (by omega)
    have b := err_bound (hw := hw) (r := fun j => R j) (P := P) hq (fun i v h => room i (v+i) h) (fun i v h => weak i (v+i) h) hi m
    have e1 : sumFrom (fun t => spin (Rule30Realization.evol x t i)) (0+(i+1)) m = sumFrom (fun t => hit (s t) i) 1 m := by
      rw [show 0+(i+1) = 1+i by omega, ← sumFrom_shift]
      exact sumFrom_congr fun v _ _ => by
        rw [hx]; exact congrArg spin (ray_stream stream_open v i 0)
    have e2 : sumFrom (p i) (0+(i+1)) m = sumFrom (P i) 1 m := by
      rw [show 0+(i+1) = 1+i by omega, ← sumFrom_shift]
    rw [sumFrom_split _ 0 (i+1) m, sumFrom_split (p i) 0 (i+1) m, e1, e2]
    unfold err at b
    change _ ≤ q * sumFrom (fun t => hit (s t) i) 1 m - _ ∧ q * sumFrom (fun t => hit (s t) i) 1 m - _ ≤ _ at b
    constructor <;> grind

theorem evol_shift (x : Int → Bool) (a : Int) : ∀ t p,
    Rule30Realization.evol (fun j => x (j-a)) t p = Rule30Realization.evol x t (p-a)
  | 0, _ => rfl
  | t+1, p => by
    simp only [Rule30Realization.evol]
    rw [evol_shift x a t, evol_shift x a t, evol_shift x a t,
      show p-1-a = p-a-1 by omega, show p+1-a = p-a+1 by omega]

/-- The spin sum of column `i` over the first `n` ticks. -/
def lead (x : Int → Bool) (i : Int) (n : Nat) : Int := sumFrom (fun t => spin (Rule30Realization.evol x t i)) 0 n

/-- The scale of the band of radius `r`. -/
def scale (r : Nat) : Int := 16^(2*r+1)

theorem scale_pos (r : Nat) : 0 < scale r := Int.pow_pos (by decide)

/-- **One column alone, for every radius.** Fix the initial cells from `-r` eastwards. The centre's spin sum
follows any chosen sequence of steps -1, 0 and 1, at scale `16^(2r+1)`, while the spin sums of the other columns
within `r` stay bounded for all time. One constant serves every right half and every sequence. -/
theorem follow_alone (r : Nat) : ∃ K : Int, ∀ (R : Int → Bool) (e : Nat → Int), (∀ t, -1 ≤ e t ∧ e t ≤ 1) →
    ∃ x : Int → Bool, (∀ j, -(r:Int) ≤ j → x j = R j) ∧
    (∀ n, -K ≤ scale r * lead x 0 n - sumFrom e 0 n ∧ scale r * lead x 0 n - sumFrom e 0 n ≤ K) ∧
    ∀ i : Int, -(r:Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -K ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, control⟩ := control (2*r+1) (by omega)
  have Z := scale_pos r
  refine ⟨(scale r + 1) * K, fun R e he => ?_⟩
  obtain ⟨y, right, close⟩ := control (fun j => R (j-r)) (scale r) (fun i t => if i = r then e t else 0) Z
    (fun i t _ => by
      change -scale r ≤ scale r * _ ∧ scale r * _ ≤ _
      split
      · have a := Int.mul_le_mul_of_nonneg_left (he t).1 (Int.le_of_lt Z)
        have b := Int.mul_le_mul_of_nonneg_left (he t).2 (Int.le_of_lt Z)
        omega
      · omega)
  have K0 : 0 ≤ K := by
    have := (close 0 (by omega) 0).2
    simp only [sumFrom] at this
    by_cases h : 0 ≤ K
    · exact h
    · have := Int.mul_pos (show 0 < -K by omega) Z; grind
  have big := Int.mul_nonneg K0 (Int.le_of_lt Z)
  refine ⟨fun j => y (j+r), fun j hj => ?_, fun n => ?_, fun i lo hi ne n => ?_⟩
  · have := right (j+r) (by omega)
    simpa using this
  all_goals
    have mv (i : Int) : lead (fun j => y (j+r)) i n = lead y (i+r) n := by
      refine sumFrom_congr fun t _ _ => congrArg spin ?_
      have := evol_shift y (-(r:Int)) t i
      simpa [Int.sub_neg] using this
  · have := close r (by omega) n
    rw [mv]; simp only [ite_true, Int.zero_add] at this ⊢
    change _ ≤ scale r * lead y r n - sumFrom e 0 n ∧ scale r * lead y r n - sumFrom e 0 n ≤ _ at this
    constructor <;> grind
  · have := close (i+r).toNat (by omega) n
    rw [mv]
    simp only [show ¬ (i+r).toNat = r by omega, ite_false, sumFrom_const, show (((i+r).toNat : Nat) : Int) = i+r by omega] at this
    change _ ≤ scale r * lead y (i+r) n - _ ∧ scale r * lead y (i+r) n - _ ≤ _ at this
    generalize lead y (i+r) n = S at this ⊢
    constructor
    · by_cases h : -K ≤ S
      · grind
      · have := Int.mul_pos (show 0 < -K - S by omega) Z; grind
    · by_cases h : S ≤ K
      · grind
      · have := Int.mul_pos (show 0 < S - K by omega) Z; grind

/-- **An isolated centre bias, for every radius.** The centre can lead by `n/16^(2r+1)` for ever, within a
constant, beside `2r` neighbours with bounded spin sums. -/
theorem isolated (r : Nat) : ∃ K : Int, ∀ R : Int → Bool, ∃ x : Int → Bool, (∀ j, -(r:Int) ≤ j → x j = R j) ∧
    (∀ n : Nat, -K ≤ scale r * lead x 0 n - n ∧ scale r * lead x 0 n - n ≤ K) ∧
    ∀ i : Int, -(r:Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -K ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, h⟩ := follow_alone r
  refine ⟨K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R (fun _ => 1) (fun _ => by omega)
  exact ⟨x, a, fun n => by have := b n; rwa [sumFrom_const, Int.mul_one] at this, c⟩

/-- Alternating steps, constant on each interval from `4^k` to `4^(k+1)`. -/
def sway (t : Nat) : Int := if (Nat.log2 t / 2) % 2 = 0 then 1 else -1

theorem sway_block {k t : Nat} (lo : 4^k ≤ t) (hi : t < 4^(k+1)) : sway t = if k % 2 = 0 then 1 else -1 := by
  rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul] at lo hi
  have two : 0 < 2^(2*k) := Nat.pow_pos (by decide)
  have a := (Nat.le_log2 (by omega)).2 lo
  have b := (Nat.log2_lt (by omega)).2 hi
  unfold sway; rw [show Nat.log2 t / 2 = k by omega]

/-- **No limiting density.** Beside `2r` neighbours with bounded spin sums, the centre can lead by about
`n/(2*16^(2r+1))` in one direction at `n = 4^(k+1)` for every even `k`, and in the other for every odd `k`. -/
theorem restless (r : Nat) : ∃ K : Int, ∀ R : Int → Bool, ∃ x : Int → Bool, (∀ j, -(r:Int) ≤ j → x j = R j) ∧
    (∀ k : Nat, (4:Int)^(k+1) - K ≤ (if k % 2 = 0 then 1 else -1) * (2 * scale r * lead x 0 (4^(k+1)))) ∧
    ∀ i : Int, -(r:Int) ≤ i → i ≤ r → i ≠ 0 → ∀ n, -K ≤ lead x i n ∧ lead x i n ≤ K := by
  obtain ⟨K, h⟩ := follow_alone r
  have unit : ∀ t, -1 ≤ sway t ∧ sway t ≤ 1 := fun t => by unfold sway; split <;> omega
  refine ⟨2*K, fun R => ?_⟩
  obtain ⟨x, a, b, c⟩ := h R sway unit
  refine ⟨x, a, fun k => ?_, fun i lo hi ne n => by
    have := c i lo hi ne n; have := (c i lo hi ne 0); simp only [lead, sumFrom] at this; omega⟩
  have b := b (4^(k+1))
  have early := abs_sum (f := sway) (k := 0) (n := 4^k) (c := 1) fun t _ _ => unit t
  have split : sumFrom sway 0 (4^(k+1)) = sumFrom sway 0 (4^k) + (3*4^k : Nat) * (if k % 2 = 0 then 1 else -1) := by
    rw [show 4^(k+1) = 4^k + 3*4^k by rw [Nat.pow_succ]; omega, sumFrom_split, ← sumFrom_const _ (0+4^k)]
    congr 1
    exact sumFrom_congr fun t lo hi => sway_block (by omega) (by rw [Nat.pow_succ]; omega)
  have cast : ((4^k : Nat) : Int) = 4^k := by simp
  have p : (0:Int) < 4^k := Int.pow_pos (by decide)
  rw [split] at b
  rw [Int.pow_succ]
  generalize lead x 0 (4^(k+1)) = S at b ⊢
  split at b <;> rename_i h <;> simp only [h, ite_true, ite_false] <;> grind

/-! ### Every column at once -/

/-- The constant of `control` for the band of radius `r`. -/
noncomputable def slack (r : Nat) : Int := Classical.choose (control (2*r+1) (by omega))

theorem slack_nonneg (r : Nat) : 0 ≤ slack r := by
  obtain ⟨x, _, h⟩ := Classical.choose_spec (control (2*r+1) (by omega)) (fun _ => false) 1 (fun _ _ => 0) (by decide)
    (fun _ _ _ => by omega)
  have := (h 0 (by omega) 0).2
  simpa [sumFrom, slack] using this

/-- From tick `T` on, the band of radius `r` can be steered afresh. Nothing seen so far in the columns from
`-r` eastwards changes. -/
theorem restage (y : Int → Bool) (r T : Nat) (q : Int) (hq : 0 < q) (p : Int → Nat → Int)
    (small : ∀ i t, -(r:Int) ≤ i → i ≤ r → T ≤ t → -q ≤ 16^(2*r+1) * p i t ∧ 16^(2*r+1) * p i t ≤ q) :
    ∃ x : Int → Bool, (∀ j, -(r:Int) ≤ j → x j = y j) ∧
      (∀ t, t ≤ T → ∀ i, -(r:Int) ≤ i → Rule30Realization.evol x t i = Rule30Realization.evol y t i) ∧
      ∀ i, -(r:Int) ≤ i → i ≤ r → ∀ n,
        -(slack r * q) ≤ q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) T n - sumFrom (p i) T n ∧
        q * sumFrom (fun t => spin (Rule30Realization.evol x t i)) T n - sumFrom (p i) T n ≤ slack r * q := by
  obtain ⟨z, right, close⟩ := Classical.choose_spec (control (2*r+1) (by omega))
    (fun j => Rule30Realization.evol y T (j-r)) q (fun i t => p (i-r) (t+T)) hq
    (fun i t hi => small _ _ (by omega) (by omega) (by omega))
  obtain ⟨u, init, col, left, _⟩ := Rule30GapBirthArrival.prescribe_terminal_left T (fun j => y (j-r)) z
    (fun t => Rule30Realization.evol y t (-r))
  have past : ∀ t, t ≤ T → ∀ i : Int, 0 ≤ i → Rule30Realization.evol u t i = Rule30Realization.evol y t (i-r) := by
    intro t
    induction t with
    | zero =>
      intro ht i hi
      by_cases h : i = 0
      · subst h; rw [col 0 ht, Int.zero_sub]
      · exact init i (by omega)
    | succ t ih =>
      intro ht i hi
      by_cases h : i = 0
      · subst h; rw [col _ ht, Int.zero_sub]
      · rw [Rule30Realization.evol, Rule30Realization.evol, ih (by omega) _ (by omega), ih (by omega) _ (by omega),
          ih (by omega) _ (by omega), show i-1-r = i-r-1 by omega, show i+1-r = i-r+1 by omega]
  have row : Rule30Realization.evol u T = z := by
    funext i
    by_cases h : i < 0
    · exact left i h
    · rw [past T (Nat.le_refl _) i (by omega), right i (by omega)]
  have mv (t : Nat) (i : Int) : Rule30Realization.evol (fun j => u (j+r)) t i = Rule30Realization.evol u t (i+r) := by
    have := evol_shift u (-(r:Int)) t i
    simpa [Int.sub_neg] using this
  refine ⟨fun j => u (j+r), fun j hj => ?_, fun t ht i hi => ?_, fun i lo hi n => ?_⟩
  · have := past 0 (Nat.zero_le _) (j+r) (by omega)
    simpa [Rule30Realization.evol] using this
  · rw [mv, past t ht _ (by omega), show i+r-r = i by omega]
  · have c := close (i+r).toNat (by omega) n
    have e1 : sumFrom (fun t => spin (Rule30Realization.evol (fun j => u (j+r)) t i)) T n =
        sumFrom (fun t => spin (Rule30Realization.evol z t ((i+r).toNat : Nat))) 0 n := by
      rw [← Nat.zero_add T, ← sumFrom_shift]
      exact sumFrom_congr fun t _ _ => by
        rw [mv, Nat.add_comm t, ← row, Rule30ZeroBoundaryBarriers.evol_restart, show (((i+r).toNat : Nat) : Int) = i+r by omega]
    have e2 : sumFrom (p i) T n = sumFrom (fun t => p (((i+r).toNat : Nat)-r) (t+T)) 0 n := by
      rw [show (((i+r).toNat : Nat) : Int) - r = i by omega, sumFrom_shift, Nat.zero_add]
    rw [e1, e2]; exact c

/-- One history for a widening band. In stage `r`, from tick `T r` to tick `T (r+1)`, every column within `r`
of the centre follows its targets for that stage within `slack r`. -/
theorem stages (T : Nat → Nat) (mono : ∀ r, T r ≤ T (r+1)) (q : Nat → Int) (hq : ∀ r, 0 < q r)
    (p : Nat → Int → Nat → Int) (small : ∀ (r : Nat) (i : Int) (t : Nat), -(r:Int) ≤ i → i ≤ r → T r ≤ t →
      -q r ≤ 16^(2*r+1) * p r i t ∧ 16^(2*r+1) * p r i t ≤ q r) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧ ∀ (r : Nat) (i : Int), -(r:Int) ≤ i → i ≤ r → ∀ n, T r + n ≤ T (r+1) →
      -(slack r * q r) ≤ q r * sumFrom (fun t => spin (Rule30Realization.evol x t i)) (T r) n - sumFrom (p r i) (T r) n ∧
      q r * sumFrom (fun t => spin (Rule30Realization.evol x t i)) (T r) n - sumFrom (p r i) (T r) n ≤ slack r * q r := by
  let X : Nat → Int → Bool := fun s => Nat.rec R (fun r y => Classical.choose (restage y r (T r) (q r) (hq r) (p r) (small r))) s
  have step (r : Nat) := Classical.choose_spec (restage (X r) r (T r) (q r) (hq r) (p r) (small r))
  change ∀ r, (∀ j, _ → X (r+1) j = X r j) ∧ (∀ t, t ≤ T r → ∀ i, _ →
    Rule30Realization.evol (X (r+1)) t i = Rule30Realization.evol (X r) t i) ∧ _ at step
  have later (r d : Nat) : T r ≤ T (r+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (mono _)
  have agree (r d : Nat) : ∀ j, -(r:Int) ≤ j → X (r+d) j = X r j := by
    induction d with
    | zero => intro j _; rfl
    | succ d ih => intro j hj; rw [← Nat.add_assoc, (step (r+d)).1 j (by omega), ih j hj]
  have kept (r d : Nat) : ∀ t, t ≤ T r → ∀ i, -(r:Int) ≤ i →
      Rule30Realization.evol (X (r+d)) t i = Rule30Realization.evol (X r) t i := by
    induction d with
    | zero => intro t _ i _; rfl
    | succ d ih =>
      intro t ht i hi
      rw [← Nat.add_assoc, (step (r+d)).2.1 t (Nat.le_trans ht (later r d)) i (by omega), ih t ht i hi]
  let x : Int → Bool := fun j => X j.natAbs j
  have limit (j : Int) (s : Nat) (h : j.natAbs ≤ s) : x j = X s j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (agree _ d j (by omega)).symm
  have seen (r t : Nat) (i : Int) (ht : t ≤ T r) (hi : -(r:Int) ≤ i) :
      Rule30Realization.evol x t i = Rule30Realization.evol (X r) t i := by
    rw [← kept r (i.natAbs+t) t ht i hi]
    exact Rule30LightCone.evol_window fun j lo hi => limit j _ (by omega)
  refine ⟨x, fun j hj => ?_, fun r i lo hi n hn => ?_⟩
  · have := agree 0 j.natAbs j (by omega)
    rw [Nat.zero_add] at this; exact this
  · have same : sumFrom (fun t => spin (Rule30Realization.evol x t i)) (T r) n =
        sumFrom (fun t => spin (Rule30Realization.evol (X (r+1)) t i)) (T r) n :=
      sumFrom_congr fun t _ b => by rw [seen (r+1) t i (by omega) (by omega)]
    rw [same]; exact (step r).2.2 i lo hi n

theorem scale_mono {s r : Nat} (h : s ≤ r) : scale s ≤ scale r := by
  have := Nat.pow_le_pow_right (n := 16) (by decide) (show 2*s+1 ≤ 2*r+1 by omega)
  unfold scale; exact_mod_cast this

theorem scale_succ (r : Nat) : scale (r+1) = 256 * scale r := by
  unfold scale; rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega

theorem scale_big (r : Nat) : 2*(r:Int) ≤ scale r := by
  induction r with
  | zero => decide
  | succ r ih => rw [scale_succ]; have := scale_pos r; omega

/-- Total slack of the stages before `r`. -/
noncomputable def spent (r : Nat) : Int := sumFrom slack 0 r

theorem spent_succ (r : Nat) : spent (r+1) = spent r + slack r := by
  unfold spent; rw [sumFrom_last, Nat.zero_add]

theorem spent_nonneg (r : Nat) : 0 ≤ spent r := by
  induction r with
  | zero => exact Int.le_refl _
  | succ r ih => rw [spent_succ]; have := slack_nonneg r; omega

/-- Stage starts so late that the allowance `g` and the elapsed time dwarf everything spent before. -/
theorem timetable (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) :
    ∃ T : Nat → Nat, T 0 = 0 ∧ (∀ r, T r < T (r+1)) ∧ ∀ r, 1 ≤ r → ∀ n, T r ≤ n →
      spent (r+1) + r ≤ g n ∧ 2 * scale r ≤ g n ∧ 2 * (scale r * (spent (r+1) + r)) ≤ n := by
  let need (r : Nat) : Nat := Classical.choose (grow (spent (r+1) + r + 2 * scale r).toNat) +
    (2 * (scale r * (spent (r+1) + r))).toNat
  let T : Nat → Nat := fun r => Nat.rec 0 (fun r t => t + 1 + need (r+1)) r
  have step (r : Nat) : T (r+1) = T r + 1 + need (r+1) := rfl
  refine ⟨T, rfl, fun r => by rw [step]; omega, fun r hr n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
  rw [step] at hn
  have a := Classical.choose_spec (grow (spent (k+1+1) + (k+1 : Nat) + 2 * scale (k+1)).toNat) n
    (by simp only [need] at hn; omega)
  have b : (2 * (scale (k+1) * (spent (k+1+1) + (k+1 : Nat)))).toNat ≤ n := by simp only [need] at hn; omega
  have := spent_nonneg (k+1+1); have := scale_pos (k+1)
  exact ⟨by omega, by omega, by omega⟩

theorem locate {T : Nat → Nat} (up : ∀ r, T r < T (r+1)) {s n : Nat} (h : T s ≤ n) :
    ∃ r, s ≤ r ∧ T r ≤ n ∧ n < T (r+1) := by
  induction n with
  | zero => exact ⟨s, Nat.le_refl _, h, by have := up s; omega⟩
  | succ n ih =>
    by_cases k : T s = n+1
    · exact ⟨s, Nat.le_refl _, h, by have := up s; omega⟩
    · obtain ⟨r, a, b, c⟩ := ih (by omega)
      by_cases e : n+1 < T (r+1)
      · exact ⟨r, a, by omega, e⟩
      · exact ⟨r+1, by omega, by omega, by have := up (r+1); omega⟩

/-- What the stages give for one column that joins at stage `m` with target sign `μ`. -/
structure Follows (T : Nat → Nat) (f : Nat → Int) (μ : Int) (m : Nat) : Prop where
  up : ∀ r, T r < T (r+1)
  unit : ∀ t, -1 ≤ f t ∧ f t ≤ 1
  near : ∀ r, m ≤ r → ∀ n, T r + n ≤ T (r+1) →
    -(slack r * scale r) ≤ scale r * sumFrom f (T r) n - n * μ ∧
    scale r * sumFrom f (T r) n - n * μ ≤ slack r * scale r

theorem begin_bound {f : Nat → Int} (unit : ∀ t, -1 ≤ f t ∧ f t ≤ 1) (n : Nat) :
    -(n:Int) ≤ sumFrom f 0 n ∧ sumFrom f 0 n ≤ n := by
  have := abs_sum (f := f) (k := 0) (n := n) (c := 1) fun t _ _ => unit t
  omega

theorem cancel_scale {r : Nat} {a b : Int} (h : scale r * a ≤ scale r * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h (scale_pos r)

/-- A column with target zero keeps within the slack spent so far. -/
theorem Follows.quiet {T f m} (h : Follows T f 0 m) {r : Nat} (hr : m ≤ r) {n : Nat} (lo : T r ≤ n) (hi : n ≤ T (r+1)) :
    -(T m + spent (r+1)) ≤ sumFrom f 0 n ∧ sumFrom f 0 n ≤ T m + spent (r+1) := by
  have part (r : Nat) (hr : m ≤ r) (k : Nat) (hk : T r + k ≤ T (r+1)) :
      -slack r ≤ sumFrom f (T r) k ∧ sumFrom f (T r) k ≤ slack r := by
    have := h.near r hr k hk
    constructor <;> apply cancel_scale (r := r) <;> grind
  have start : ∀ d, -(T m + spent (m+d)) ≤ sumFrom f 0 (T (m+d)) ∧ sumFrom f 0 (T (m+d)) ≤ T m + spent (m+d) := by
    intro d
    induction d with
    | zero => have := begin_bound h.unit (T m); have := spent_nonneg m; simp only [Nat.add_zero]; omega
    | succ d ih =>
      have u := h.up (m+d)
      have := part (m+d) (by omega) (T (m+d+1) - T (m+d)) (by omega)
      rw [← Nat.add_assoc, show T (m+d+1) = T (m+d) + (T (m+d+1) - T (m+d)) by omega, sumFrom_split, spent_succ,
        Nat.zero_add]
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  have a := start d; have b := part (m+d) (by omega) k hi
  rw [sumFrom_split, spent_succ, Nat.zero_add]; omega

/-- A column with target one gains at least one part in the current scale. -/
theorem Follows.leads {T f m} (h : Follows T f 1 m) {r : Nat} (hr : m ≤ r) {n : Nat} (lo : T r ≤ n) (hi : n ≤ T (r+1)) :
    (n:Int) - T m - (spent (r+1) + T m) * scale r ≤ scale r * sumFrom f 0 n := by
  have start : ∀ d, (T (m+d) : Int) - T m - (spent (m+d) + T m) * scale (m+d) ≤
      scale (m+d) * sumFrom f 0 (T (m+d)) := by
    intro d
    induction d with
    | zero =>
      have a := Int.mul_le_mul_of_nonneg_left (begin_bound h.unit (T m)).1 (Int.le_of_lt (scale_pos m))
      have b := Int.mul_nonneg (spent_nonneg m) (Int.le_of_lt (scale_pos m))
      simp only [Nat.add_zero]; grind
    | succ d ih =>
      have u := h.up (m+d)
      have near := (h.near (m+d) (by omega) (T (m+d+1) - T (m+d)) (by omega)).1
      have later : (T m : Int) ≤ T (m+d) := by
        clear ih near u
        induction d with
        | zero => exact Int.le_refl _
        | succ d ih => have := h.up (m+d); rw [← Nat.add_assoc]; omega
      have cut : sumFrom f 0 (T (m+d+1)) = sumFrom f 0 (T (m+d)) + sumFrom f (T (m+d)) (T (m+d+1) - T (m+d)) := by
        conv => lhs; rw [show T (m+d+1) = T (m+d) + (T (m+d+1) - T (m+d)) by omega]
        rw [sumFrom_split, Nat.zero_add]
      have len : ((T (m+d+1) - T (m+d) : Nat) : Int) = T (m+d+1) - T (m+d) := by omega
      rw [← Nat.add_assoc, scale_succ, spent_succ, cut]
      rw [len] at near
      grind
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  have a := start d; have b := (h.near (m+d) (by omega) k hi).1
  rw [sumFrom_split, spent_succ, Nat.zero_add]
  have : ((T (m+d) + k : Nat) : Int) = T (m+d) + k := by omega
  rw [this]; grind

/-- Whatever its target, a column's sum is small beside the elapsed time once the scale is large. -/
theorem Follows.small {T f μ m} (h : Follows T f μ m) (hμ : -1 ≤ μ ∧ μ ≤ 1) {s r : Nat} (hs : m ≤ s) (hr : s ≤ r) {n : Nat}
    (lo : T r ≤ n) (hi : n ≤ T (r+1)) :
    -(scale s * (T s + spent (r+1)) + n) ≤ scale s * sumFrom f 0 n ∧
    scale s * sumFrom f 0 n ≤ scale s * (T s + spent (r+1)) + n := by
  have part (r : Nat) (hr : s ≤ r) (k : Nat) (hk : T r + k ≤ T (r+1)) :
      -(scale s * slack r + k) ≤ scale s * sumFrom f (T r) k ∧ scale s * sumFrom f (T r) k ≤ scale s * slack r + k := by
    have near := h.near r (by omega) k hk
    have m1 := Int.mul_nonneg (show (0:Int) ≤ k by omega) (show 0 ≤ 1-μ by omega)
    have m2 := Int.mul_nonneg (show (0:Int) ≤ k by omega) (show 0 ≤ 1+μ by omega)
    have sm := scale_mono hr
    have sp := scale_pos s
    have squeeze (c : Int) (hc : scale r * c ≤ k) : scale s * c ≤ k := by
      by_cases z : 0 ≤ c
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right sm z) hc
      · have := Int.mul_nonneg (Int.le_of_lt sp) (show 0 ≤ -c by omega); grind
    have a := squeeze (sumFrom f (T r) k - slack r) (by grind)
    have b := squeeze (-sumFrom f (T r) k - slack r) (by grind)
    constructor <;> grind
  have start : ∀ d, -(scale s * (T s + spent (s+d)) + T (s+d)) ≤ scale s * sumFrom f 0 (T (s+d)) ∧
      scale s * sumFrom f 0 (T (s+d)) ≤ scale s * (T s + spent (s+d)) + T (s+d) := by
    intro d
    induction d with
    | zero =>
      have a := Int.mul_le_mul_of_nonneg_left (begin_bound h.unit (T s)).1 (Int.le_of_lt (scale_pos s))
      have c := Int.mul_le_mul_of_nonneg_left (begin_bound h.unit (T s)).2 (Int.le_of_lt (scale_pos s))
      have b := Int.mul_nonneg (Int.le_of_lt (scale_pos s)) (spent_nonneg s)
      simp only [Nat.add_zero]; constructor <;> grind
    | succ d ih =>
      have u := h.up (s+d)
      have p := part (s+d) (by omega) (T (s+d+1) - T (s+d)) (by omega)
      have cut : sumFrom f 0 (T (s+d+1)) = sumFrom f 0 (T (s+d)) + sumFrom f (T (s+d)) (T (s+d+1) - T (s+d)) := by
        conv => lhs; rw [show T (s+d+1) = T (s+d) + (T (s+d+1) - T (s+d)) by omega]
        rw [sumFrom_split, Nat.zero_add]
      have len : ((T (s+d+1) - T (s+d) : Nat) : Int) = T (s+d+1) - T (s+d) := by omega
      rw [← Nat.add_assoc, spent_succ, cut]
      rw [len] at p
      constructor <;> grind
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  have a := start d; have b := part (s+d) (by omega) k hi
  rw [sumFrom_split, spent_succ, Nat.zero_add]
  have : ((T (s+d) + k : Nat) : Int) = T (s+d) + k := by omega
  rw [this]; constructor <;> grind

theorem sumFrom_neg (f : Nat → Int) (k n : Nat) : sumFrom (fun t => -f t) k n = - sumFrom f k n := by
  rw [← Int.neg_one_mul, ← sumFrom_mul]; exact sumFrom_congr fun _ _ _ => by omega

/-- **Every column at once.** Fix the initial cells from the centre eastwards, any allowance `g` tending to
infinity, however slowly, and any choice of sign or zero for each column. In one history every column marked
zero has its spin sum eventually within `g`, every signed column leads in its own direction by at least
`n / g n`, and all the same every column has density one half. -/
theorem everywhere (g : Nat → Nat) (grow : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ g n) (μ : Int → Int)
    (hμ : ∀ i, μ i = -1 ∨ μ i = 0 ∨ μ i = 1) (R : Int → Bool) :
    ∃ x : Int → Bool, (∀ j, 0 ≤ j → x j = R j) ∧
      (∀ i, μ i = 0 → ∃ N, ∀ n, N ≤ n → -(g n : Int) ≤ lead x i n ∧ lead x i n ≤ g n) ∧
      (∀ i, μ i ≠ 0 → ∃ N, ∀ n : Nat, N ≤ n → (n:Int) ≤ g n * (μ i * lead x i n)) ∧
      ∀ i, ∀ M : Nat, ∃ N, ∀ n : Nat, N ≤ n → -(n:Int) ≤ M * lead x i n ∧ M * lead x i n ≤ n := by
  obtain ⟨T, _, up, late⟩ := timetable g grow
  obtain ⟨x, right, track⟩ := stages T (fun r => Nat.le_of_lt (up r)) scale scale_pos (fun _ i _ => μ i)
    (fun r i t _ _ _ => by have := scale_pos r; change -scale r ≤ scale r * _ ∧ scale r * _ ≤ _; rcases hμ i with h | h | h <;> rw [h] <;> omega) R
  have unit (i : Int) (t : Nat) : -1 ≤ spin (Rule30Realization.evol x t i) ∧ spin (Rule30Realization.evol x t i) ≤ 1 := by
    have := spin_abs (Rule30Realization.evol x t i); omega
  have base (i : Int) : Follows T (fun t => spin (Rule30Realization.evol x t i)) (μ i) i.natAbs :=
    ⟨up, unit i, fun r hr n hn => by
      have := track r i (by omega) (by omega) n hn
      rwa [sumFrom_const] at this⟩
  refine ⟨x, right, fun i hi => ?_, fun i hi => ?_, fun i M => ?_⟩
  · have b := base i; rw [hi] at b
    refine ⟨T (i.natAbs + T i.natAbs + 1), fun n hn => ?_⟩
    obtain ⟨r, hr, lo, hi⟩ := locate up hn
    have q := b.quiet (r := r) (by omega) lo (by omega)
    have l := (late r (by omega) n lo).1
    unfold lead; omega
  · have lead1 : Follows T (fun t => μ i * spin (Rule30Realization.evol x t i)) 1 i.natAbs := by
      have b := base i
      rcases hμ i with h | h | h
      · refine ⟨up, fun t => by have := unit i t; rw [h]; omega, fun r hr n hn => ?_⟩
        have := b.near r hr n hn
        rw [h] at this ⊢
        have flip : sumFrom (fun t => -1 * spin (Rule30Realization.evol x t i)) (T r) n =
            -sumFrom (fun t => spin (Rule30Realization.evol x t i)) (T r) n := by rw [sumFrom_mul]; omega
        rw [flip]; constructor <;> grind
      · exact absurd h hi
      · rw [h] at b ⊢; simpa only [Int.one_mul] using b
    refine ⟨T (i.natAbs + 2 * T i.natAbs + 1), fun n hn => ?_⟩
    obtain ⟨r, hr, lo, hi'⟩ := locate up hn
    have a := lead1.leads (r := r) (by omega) lo (by omega)
    obtain ⟨_, l2, l3⟩ := late r (by omega) n lo
    rw [sumFrom_mul] at a
    change _ ≤ scale r * (μ i * lead x i n) at a
    have sp := scale_pos r
    have extra := Int.mul_nonneg (show (0:Int) ≤ r - 2 * T i.natAbs by omega) (Int.le_of_lt sp)
    have tm := Int.mul_nonneg (show (0:Int) ≤ T i.natAbs by omega) (show 0 ≤ scale r - 1 by omega)
    generalize μ i * lead x i n = c at a ⊢
    have half : (n:Int) ≤ 2 * scale r * c := by grind
    have c0 : 0 ≤ c := by
      by_cases z : 0 ≤ c
      · exact z
      · have := Int.mul_pos (show 0 < 2 * scale r by omega) (show 0 < -c by omega); grind
    exact Int.le_trans half (Int.mul_le_mul_of_nonneg_right l2 c0)
  · let s := i.natAbs + M
    refine ⟨T (s + T s + 1), fun n hn => ?_⟩
    obtain ⟨r, hr, lo, hi⟩ := locate up hn
    have a := (base i).small (by have := hμ i; omega) (s := s) (r := r) (by omega) (by omega) lo (by omega)
    obtain ⟨_, _, l3⟩ := late r (by omega) n lo
    change _ ≤ scale s * lead x i n ∧ scale s * lead x i n ≤ _ at a
    have sm := scale_mono (show s ≤ r by omega)
    have sp := scale_pos s
    have nn := spent_nonneg (r+1)
    have b1 := Int.mul_le_mul sm (show (T s : Int) + spent (r+1) ≤ spent (r+1) + r by omega) (by omega) (by omega)
    have big := scale_big s
    generalize lead x i n = c at a ⊢
    have both : -(2*(n:Int)) ≤ scale s * c ∧ scale s * c ≤ 2*n := by omega
    have M0 : 2*(M:Int) ≤ scale s := by omega
    constructor
    · by_cases z : 0 ≤ c
      · have := Int.mul_nonneg (show (0:Int) ≤ M by omega) z; omega
      · have := Int.mul_le_mul_of_nonneg_right M0 (show 0 ≤ -c by omega); grind
    · by_cases z : 0 ≤ c
      · have := Int.mul_le_mul_of_nonneg_right M0 z; grind
      · have := Int.mul_nonneg (show (0:Int) ≤ M by omega) (show 0 ≤ -c by omega); grind

end Rule30ColumnControl
#print axioms Rule30ColumnControl.control
#print axioms Rule30ColumnControl.follow_alone
#print axioms Rule30ColumnControl.isolated
#print axioms Rule30ColumnControl.restless
#print axioms Rule30ColumnControl.stages
#print axioms Rule30ColumnControl.everywhere

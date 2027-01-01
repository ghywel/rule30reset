import Ruliology.CellularAutomata.Rule30EtherEdgeZero
import Ruliology.CellularAutomata.Rule30FastImage
import Ruliology.CellularAutomata.Rule30HealingBound
import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30RunEnvelopes

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### From the kit, newer than the verifier's commit (Trevor Cappallo with Claude): the declarations used from Rule30Emulation -/

namespace Rule30Emulation
set_option autoImplicit false
open Rule30Jen (rule)
open Rule30Realization (evol)

theorem evol_add (x : Int → Bool) (s : Nat) :
    ∀ (t : Nat) (p : Int), evol x (s + t) p = evol (evol x s) t p
  | 0, _ => rfl
  | t + 1, p => by
      show rule (evol x (s + t) (p - 1)) (evol x (s + t) p) (evol x (s + t) (p + 1)) = _
      rw [evol_add x s t, evol_add x s t, evol_add x s t]
      rfl

end Rule30Emulation

/-! ### From the kit, newer than the verifier's commit (@ParkerGrootenhuis with OpenAI Codex and Claude): the declarations used from Rule30CenterLayer -/

namespace Rule30CenterLayer
set_option autoImplicit false
open Rule30Jen (rule)
open Rule30Realization (evol conf realize)

theorem evol_after (x : Int → Bool) (t : Nat) (p : Int) : evol (evol x 1) t p = evol x (t + 1) p := by
  rw [Nat.add_comm, Rule30Emulation.evol_add]

/-- The cells `j + 1, j, j - 1, …` of the predecessor, solved from east to west. -/
def back (u : Int → Bool) (j : Nat) : Nat → Bool
  | 0 => false
  | 1 => false
  | n + 2 => xor (u ((j : Int) - n)) (back u j (n + 1) || back u j n)

end Rule30CenterLayer

namespace Rule30CenterLayer
set_option autoImplicit false
open Rule30Jen (rule)
open Rule30Realization (evol conf realize)
open Rule30Jen (cell)
open Rule30Realization (seed evol_seed)

/-- A number below `2 ^ n` with prescribed bits. -/
theorem exists_bits (f : Nat → Bool) : ∀ n, ∃ w, w < 2 ^ n ∧ ∀ i, i < n → w.testBit i = f i
  | 0 => ⟨0, by decide, fun i h => by omega⟩
  | n + 1 => by
    obtain ⟨w, hw, bits⟩ := exists_bits f n
    refine ⟨w + 2 ^ n * (f n).toNat, ?_, fun i hi => ?_⟩
    · have : (f n).toNat ≤ 1 := by cases f n <;> decide
      have := Nat.mul_le_mul_left (2 ^ n) this
      rw [Nat.pow_succ]; omega
    · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hw]
      by_cases h : i < n
      · rw [ite_eq_left h]; exact bits i h
      · rw [ite_eq_right h, show i = n by omega, Nat.sub_self]
        cases f n <;> rfl

end Rule30CenterLayer

/-! ### From the kit, newer than the verifier's commit (3453-315h): the declarations used from Rule30AutomaticBridge -/

namespace Rule30AutomaticBridge
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

/-- A sequence periodic with period `P` from `T` on is constant along `m ↦ m + q * P`. -/
theorem periodic_add_mul {f : Nat → Bool} {T P : Nat} (hper : ∀ t, T ≤ t → f (t + P) = f t)
    {m : Nat} (hm : T ≤ m) : ∀ q : Nat, f (m + q * P) = f m
  | 0 => by simp
  | q + 1 => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), periodic_add_mul hper hm q]

/-- Two times at or beyond `T` with the same residue modulo `P` carry the same value. -/
theorem eq_of_mod_eq {f : Nat → Bool} {T P : Nat} (hper : ∀ t, T ≤ t → f (t + P) = f t)
    {m m' : Nat} (hm : T ≤ m) (hm' : T ≤ m') (hmod : m % P = m' % P) : f m = f m' := by
  rcases Nat.le_total m m' with hle | hle
  · obtain ⟨q, hq⟩ : ∃ q, m' = m + q * P := by
      have hd : P ∣ m' - m := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
      obtain ⟨q, hq⟩ := hd
      exact ⟨q, by rw [Nat.mul_comm] at hq; omega⟩
    rw [hq, periodic_add_mul hper hm q]
  · obtain ⟨q, hq⟩ : ∃ q, m = m' + q * P := by
      have hd : P ∣ m - m' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
      obtain ⟨q, hq⟩ := hd
      exact ⟨q, by rw [Nat.mul_comm] at hq; omega⟩
    rw [hq, periodic_add_mul hper hm' q]

end Rule30AutomaticBridge

/-! ### From the kit, newer than the verifier's commit (Mateus Felipe da Silveira Vieira with Claude): the declarations used from Rule30WhiteDiagonalSearch -/

namespace Rule30WhiteDiagonalSearch
noncomputable section
open Rule30Jen (rule)
open Rule30HealingBound (IsR30Z)
variable {h : Nat → Int → Bool} {P t p q w n a : Nat}

/-- Cell `(t, p)` of a tile with period 36 in every column: left diagonal `t + p` modulo 36, tick modulo 3. -/
def tile36 (t : Nat) (p : Int) : Bool := Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3 * ((t + p) % 36).toNat + t % 3)

theorem tile36_rule : IsR30Z tile36 := by
  intro t p
  have key : ∀ d < 36, ∀ s < 3, (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3 * ((d+2) % 36) + (s+1) % 3)) =
      xor (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*d+s)) (Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*((d+1) % 36)+s)
          || Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*((d+2) % 36)+s)) := by decide +kernel
  have k := key (((t:Int)+p-1) % 36).toNat (by omega) (t % 3) (by omega)
  unfold tile36
  rw [show (((t:Int)+(p-1)) % 36).toNat = (((t:Int)+p-1) % 36).toNat by omega, show (((t:Int)+p) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+1)
      % 36 by omega,
    show (((t:Int)+(p+1)) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+2) % 36 by omega,
    show ((((t+1:Nat):Int)+p) % 36).toNat = ((((t:Int)+p-1) % 36).toNat+2) % 36 by omega, show (t+1) % 3 = (t % 3 + 1) % 3 by omega]
  exact k

end
end Rule30WhiteDiagonalSearch

/-! ### From the kit, newer than the verifier's commit: the declarations used from Rule30BinaryLimits -/

namespace Rule30BinaryLimits

def Often (P : Nat → Prop) := ∀ bound, ∃ i, bound ≤ i ∧ P i

theorem split_often {P : Nat → Prop} (h : Often P) (f : Nat → Bool) :
    ∃ b, Often (fun i => P i ∧ f i = b) := by
  classical
  by_cases ht : Often (fun i => P i ∧ f i = true)
  · exact ⟨true, ht⟩
  · simp only [Often, Classical.not_forall, not_exists, not_and] at ht
    obtain ⟨u, hu⟩ := ht
    refine ⟨false, fun bound => ?_⟩
    obtain ⟨i, hi, pi⟩ := h (max bound u)
    exact ⟨i, by omega, pi, Bool.eq_false_iff.mpr (hu i (by omega) pi)⟩

structure Pool where
  pred : Nat → Prop
  often : Often pred

noncomputable def pools (bits : Nat → Nat → Bool) : Nat → Pool
  | 0 => ⟨fun _ => True, fun n => ⟨n, Nat.le_refl _, trivial⟩⟩
  | n+1 =>
    let p := pools bits n
    let pick := split_often p.often (fun i => bits i n)
    ⟨_, pick.choose_spec⟩

theorem limit_prefix (bits : Nat → Nat → Bool) :
    ∃ x : Nat → Bool, ∀ n, Often (fun i => ∀ j, j < n → bits i j = x j) := by
  let x := fun n => (split_often (pools bits n).often (fun i => bits i n)).choose
  have matchBits (n i) (h : (pools bits n).pred i) : ∀ j, j < n → bits i j = x j := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      change (pools bits n).pred i ∧ bits i n = x n at h
      intro j hj
      by_cases eq : j = n
      · exact eq ▸ h.2
      · exact ih h.1 j (by omega)
  exact ⟨x, fun n bound => by
    obtain ⟨i,hi,h⟩ := (pools bits n).often bound
    exact ⟨i,hi,matchBits n i h⟩⟩

end Rule30BinaryLimits

/-!
# Diagonals outside a black diagonal that close again after fewer than 36 lanes

Let a left-moving diagonal of a Rule 30 history be black, and let the next diagonal to the west read the
word `d`. Then `d` determines all diagonals farther out: `lane d k` is the one `k` places out,
`lane d 0` is the black one and `lane d 1` is `d`. If two neighbouring columns repeat after `p` ticks,
the black diagonal comes back `p` lanes farther out, `p` ticks later: `lane d p` is black and
`lane d (p+1)` is `d` from the letter `p` on. The same holds for every multiple of `p`.

* `lane_of_two`: if `d` has the period one or two, no lane from the fifth on is black, so the lanes
  never close.
* `closing`: if the lanes close after `p < 36` lanes, then `p = 14` or `p = 28`, and after 120 letters
  `d` reads black, black, black, white again and again.

`closing` needs a search for each `p` from 18 to 35. The word `d` is read through a window of
`q = p/2+1` letters, which decides whether lane `p` is black at a tick. A number with `2^q` bits has one
bit for every window. Shifts of such numbers find the windows that can stand between `8 q` black cells
on either side (`past`, `ahead`). The few windows that are left go on letter by letter (`search`). Then
nothing is left, except for `p = 28` the four shifts of black, black, black, white.
-/

namespace Rule30LaneSearch

open Rule30CenterLayer (exists_bits)
open Rule30FastImage (bm testBit_bm shl_mem shr_mem)
open Rule30RunEnvelopes (checkMask checkMask_spec)

/-- The diagonal `k` places outside a black left-moving diagonal, if the first one reads `d`. -/
def lane (d : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | 1, t => d t
  | k+2, t => xor (lane d k (t+1)) (lane d k t || lane d (k+1) t)

/-- Lane `k` at the tick `t` reads the letters `t, …, t + (k+1)/2 - 1`. -/
theorem lane_congr {d d' : Nat → Bool} : ∀ k t u, (∀ i, i < (k+1)/2 → d (t+i) = d' (u+i)) →
    lane d k t = lane d' k u
  | 0, _, _, _ => rfl
  | 1, _, _, h => h 0 (by omega)
  | k+2, t, u, h => by
    rw [lane, lane, lane_congr k (t+1) (u+1) fun i hi => by
        rw [Nat.add_right_comm, Nat.add_right_comm u]; exact h (i+1) (by omega),
      lane_congr k t u fun i hi => h i (by omega), lane_congr (k+1) t u fun i hi => h i (by omega)]

/-- The lanes of a word that begins `s` letters later. -/
private theorem lane_add (d : Nat → Bool) (s k t : Nat) :
    lane (fun i => d (s+i)) k t = lane d k (s+t) :=
  lane_congr _ _ _ fun i _ => by rw [Nat.add_assoc]

/-- If the first lane has the period one or two, no lane from the fifth on is black. -/
theorem lane_of_two {d : Nat → Bool} {T : Nat} (b : ∀ t, T ≤ t → d (t+2) = d t) :
    ∀ k t, T ≤ t → lane d (k+5) t = false := by
  have l3 (t : Nat) : lane d 3 t = xor (d (t+1)) (d t) := by simp [lane]
  have l4 (t : Nat) : lane d 4 t = xor (d (t+1)) (d t) := by simp [lane]
  have turn (t : Nat) (ht : T ≤ t) : xor (d (t+1+1)) (d (t+1)) = xor (d (t+1)) (d t) := by
    rw [b t ht, Bool.xor_comm]
  have l5 (t : Nat) (ht : T ≤ t) : lane d 5 t = false := by rw [lane, l3, l3, l4, turn t ht]; simp
  have l6 (t : Nat) (ht : T ≤ t) : lane d 6 t = false := by rw [lane, l4, l4, l5 t ht, turn t ht]; simp
  intro k
  suffices h : ∀ t, T ≤ t → lane d (k+5) t = false ∧ lane d (k+6) t = false from fun t ht => (h t ht).1
  induction k with
  | zero => exact fun t ht => ⟨l5 t ht, l6 t ht⟩
  | succ k ih =>
    refine fun t ht => ⟨(ih t ht).2, ?_⟩
    rw [lane, (ih (t+1) (by omega)).1, (ih t ht).1, (ih t ht).2]; rfl

/-! ### Many words in one number -/

/-- Lanes `k+1` and `k+2` of all words packed in `x`. Letter `i` of word `r` is bit `i*w+r`. -/
private def rows (w x : Nat) : Nat → Nat × Nat
  | 0 => (x, 0)
  | k+1 => ((rows w x k).2, (rows w x k).1 >>> w ^^^ ((rows w x k).1 ||| (rows w x k).2))

private theorem rows_ok (w x r k : Nat) : ∀ i,
    (rows w x k).1.testBit (i*w+r) = lane (fun j => x.testBit (j*w+r)) (k+1) i ∧
    (rows w x k).2.testBit (i*w+r) = lane (fun j => x.testBit (j*w+r)) (k+2) i := by
  induction k with
  | zero => intro i; simp [rows, lane]
  | succ k ih =>
    intro i
    refine ⟨(ih i).2, ?_⟩
    rw [rows, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      show w+(i*w+r) = (i+1)*w+r by rw [Nat.succ_mul]; omega, (ih _).1, (ih i).1, (ih i).2, ← lane]

/-- The numbers of a list, each in a field of `w` bits. -/
private def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x % 2^w ||| pack w l <<< w

private theorem pack_ok {w r : Nat} (hr : r < w) : ∀ {l : List Nat} {j x : Nat}, l[j]? = some x →
    (pack w l).testBit (j*w+r) = x.testBit r
  | y :: l, 0, x, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    rw [pack, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, e]
    simp [hr, show ¬ w ≤ r by omega]
  | y :: l, j+1, x, e => by
    have g : (j+1)*w+r = w+(j*w+r) := by rw [Nat.succ_mul]; omega
    rw [pack, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, g,
      Nat.add_sub_cancel_left,
      pack_ok hr (by simpa using e), decide_eq_false (by omega), decide_eq_true (by omega)]
    rfl

/-! ### One bit for every window -/

/-- The window of `q` letters at the tick `t`, letter `j` in the place `j % q`. -/
private def place (d : Nat → Bool) (q : Nat) : Nat → Nat → Bool
  | 0, r => d r
  | t+1, r => if r = t%q then d (t+q) else place d q t r

private theorem place_mod (d : Nat → Bool) (q : Nat) : ∀ t j, j < q → place d q t ((t+j)%q) = d (t+j)
  | 0, j, hj => by rw [place, Nat.zero_add, Nat.mod_eq_of_lt hj]
  | t+1, j, hj => by
    by_cases l : j+1 = q
    · rw [place, show t+1+j = t+q by omega, Nat.add_mod_right, ite_eq_left rfl]
    · rw [place, show t+1+j = t+(j+1) by omega, ite_eq_right, place_mod d q t (j+1) (by omega)]
      intro c
      have := Nat.sub_mod_eq_zero_of_mod_eq c
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)] at this
      omega

/-- Lanes `p` and `p+1`: bit `i*2^q+w` is their colour at a tick `t` with `t % q = i` and the window
`w`. -/
private def table (p q : Nat) : Nat × Nat :=
  rows (2^q) (pack (2^q) ((List.range (2*q)).map fun j => bm (j%q) q)) (p-1)

private theorem table_ok {p q t w : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q) (hw : w < 2^q)
    (e : ∀ j, j < q → w.testBit ((t+j)%q) = d (t+j)) :
    (table p q).1.testBit (t%q*2^q+w) = lane d p t ∧
        (table p q).2.testBit (t%q*2^q+w) = lane d (p+1) t := by
  obtain ⟨p, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
  have m := Nat.mod_lt t (show 0 < q by omega)
  have same (k : Nat) (hk : (k+1)/2 ≤ q) : lane (fun j => (pack (2^q) ((List.range (2*q)).map fun j =>
      bm (j%q) q)).testBit (j*2^q+w)) k (t%q) = lane d k t := by
    refine lane_congr _ _ _ fun j hj => ?_
    have a : ((List.range (2*q)).map fun j => bm (j%q) q)[t%q+j]? = some (bm ((t%q+j)%q) q) := by
      rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
    rw [pack_ok hw a, testBit_bm, Nat.mod_add_mod, e j (by omega), decide_eq_true hw, Bool.true_and]
  have r := rows_ok (2^q) (pack (2^q) ((List.range (2*q)).map fun j => bm (j%q) q)) w p (t%q)
  rw [table, Nat.add_sub_cancel, r.1, r.2, same _ (by omega), same _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- Letter `i` may have been anything: the windows that differ from one in `x` at most there. -/
private def join (q i x : Nat) : Nat := x ||| (x &&& bm i q) >>> 2^i ||| x <<< 2^i &&& bm i q

private theorem join_ok {q i x v w : Nat} (hv : v < 2^q) (hw : w < 2^q)
    (e : ∀ j, j < q → j ≠ i → v.testBit j = w.testBit j) (h : x.testBit w = true) :
    (join q i x).testBit v = true := by
  have e' : ∀ j, j ≠ i → v.testBit j = w.testBit j := fun j hj => by
    by_cases c : j < q
    · exact e j c hj
    · have m := Nat.pow_le_pow_right (n := 2) (by omega) (show q ≤ j by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  by_cases s : v.testBit i = w.testBit i
  · rw [show v = w from Nat.eq_of_testBit_eq fun j => by
      by_cases c : j = i
      · rw [c, s]
      · exact e' j c]
    simp [join, h]
  · have f : w ^^^ 2^i = v := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases c : j = i
      · rw [c, decide_eq_true rfl, Bool.xor_true, Bool.eq_not_of_ne s]
      · rw [e' j c, decide_eq_false (Ne.symm c), Bool.xor_false]
    cases b : w.testBit i
    · have g := shl_mem i b h
      rw [b, Bool.not_eq_false] at s
      rw [f] at g; simp [join, g, testBit_bm, hv, s]
    · have g := shr_mem (A := x &&& bm i q) i b (by simp [testBit_bm, h, hw, b])
      rw [f] at g; simp only [join, Nat.testBit_or, g, Bool.or_true, Bool.true_or]

/-- The windows that can stand at the tick `t` if lane `p` has been black for `t` ticks. -/
private def past (b q : Nat) : Nat → Nat
  | 0 => 2^2^q-1
  | t+1 => join q (t%q) (past b q t) &&& b >>> ((t+1)%q*2^q)

private theorem past_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true) :
    ∀ t w, w < 2^q → (∀ r, r < q → w.testBit r = place d q t r) →
        (past (table p q).1 q t).testBit w = true
  | 0, w, hw, _ => by rw [past, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  | t+1, w, hw, e => by
    obtain ⟨v, hv, f⟩ := exists_bits (place d q t) q
    have m (s : Nat) := Nat.mod_lt s (show 0 < q by omega)
    rw [past, Nat.testBit_and, Nat.testBit_shiftRight, join_ok hw hv (fun j hj ne => by
        rw [e j hj, f j hj, place, ite_eq_right ne]) (past_ok hp hq b t v hv f),
      (table_ok hp hq hw fun j hj => by rw [e _ (m _), place_mod d q (t+1) j hj]).1, b]
    rfl

/-- The windows that can stand at the tick `t` if lane `p` is black for `n` ticks from there on. -/
private def ahead (b q : Nat) : Nat → Nat → Nat
  | 0, _ => 2^2^q-1
  | n+1, t => join q (t%q) (ahead b q n (t+1)) &&& b >>> (t%q*2^q)

private theorem ahead_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true) :
    ∀ n t w, w < 2^q → (∀ r, r < q → w.testBit r = place d q t r) →
        (ahead (table p q).1 q n t).testBit w = true
  | 0, t, w, hw, _ => by rw [ahead, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  | n+1, t, w, hw, e => by
    obtain ⟨v, hv, f⟩ := exists_bits (place d q (t+1)) q
    have m (s : Nat) := Nat.mod_lt s (show 0 < q by omega)
    rw [ahead, Nat.testBit_and, Nat.testBit_shiftRight, join_ok hw hv (fun j hj ne => by
        rw [e j hj, f j hj, place, ite_eq_right ne]) (ahead_ok hp hq b n (t+1) v hv f),
      (table_ok hp hq hw fun j hj => by rw [e _ (m _), place_mod d q t j hj]).1, b]
    rfl

/-- The windows with many black cells of lane `p` on both sides, letter `j` in the place `j`. -/
private def both (p q : Nat) : Nat := past (table p q).1 q (q*8) &&& ahead (table p q).1 q (q*8) 0

private theorem both_ok {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (b : ∀ t, lane d p t = true)
    {t w : Nat} (ht : q*8 ≤ t) (hw : w < 2^q) (e : ∀ j, j < q → w.testBit j = d (t+j)) :
    (both p q).testBit w = true := by
  have b' (s t : Nat) : lane (fun i => d (s+i)) p t = true := by rw [lane_add, b]
  rw [both, Nat.testBit_and, past_ok hp hq (b' (t-q*8)) _ w hw fun r hr => ?_,
    ahead_ok hp hq (b' t) _ 0 w hw fun r hr => e r hr]
  · rfl
  · have := place_mod (fun i => d (t-q*8+i)) q (q*8) r hr
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at this
    rw [this, e r hr]; congr 1; omega

/-! ### The windows that are left, letter by letter -/

/-- Words `u` of `l` letters go on for `n` letters. Each window of `q` letters is in the table `b`, and
from the letter `p` on the word is lane `p+1`, `p` letters later. The words that do so to the end are
`good`. -/
private def search (good : Nat → Bool) (b c p q : Nat) : Nat → Nat → Nat → Bool
  | 0, _, u => good u
  | n+1, l, u => [u, 2^l+u].all fun v => !(b.testBit (v >>> (l+1-q)) &&
      (decide (l < p) || c.testBit ((v >>> (l-p)) % 2^q) == v.testBit l)) ||
          search good b c p q n (l+1) v

private theorem search_ok {good : Nat → Bool} {p q : Nat} {d : Nat → Bool} (hp : 0 < p) (hq : p/2 < q)
    (qp : q ≤ p)
    (b : ∀ t w, w < 2^q → (∀ j, j < q → w.testBit j = d (t+j)) → (both p q).testBit w = true)
    (f : ∀ t, lane d (p+1) t = d (t+p)) : ∀ n l u, q ≤ l → u < 2^l → (∀ i, i < l → u.testBit i = d i) →
    search good (both p q) ((table p q).2 % 2^2^q) p q n l u = true → ∃ v, good v = true ∧ ∀ i, i < l+n →
        v.testBit i = d i
  | 0, _, u, _, _, e, h => ⟨u, h, e⟩
  | n+1, l, u, hl, hu, e, h => by
    obtain ⟨v, hv, lv, ev⟩ : ∃ v ∈ [u, 2^l+u], v < 2^(l+1) ∧ ∀ i, i < l+1 → v.testBit i = d i := by
      cases s : d l with
      | false =>
        refine ⟨u, by simp, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        by_cases g : i = l
        · rw [g, s, Nat.testBit_lt_two_pow hu]
        · exact e i (by omega)
      | true =>
        refine ⟨2^l+u, by simp, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
        by_cases g : i = l
        · rw [g, s, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega)]; exact e i (by omega)
    have := List.all_eq_true.1 h v hv
    rw [b (l+1-q) _ (by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show q+(l+1-q) = l+1 by omega]; exact lv)
      (fun j hj => by rw [Nat.testBit_shiftRight]; exact ev _ (by omega)), Bool.true_and] at this
    have back : (decide (l < p) ||
      ((table p q).2 % 2^2^q).testBit ((v >>> (l-p)) % 2^q) == v.testBit l) = true := by
      by_cases s : l < p
      · simp [s]
      · have := (table_ok (d := fun i => d (l-p+i)) hp hq (t := 0) (w := (v >>> (l-p)) % 2^q)
          (Nat.mod_lt _ (Nat.two_pow_pos q)) fun j hj => by
            rw [Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
              decide_eq_true hj, ev _ (by omega)]; rfl).2
        rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_add, lane_add, f, show l-p+0+p = l by omega] at this
        rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos q)), this,
          ev l (by omega)]; simp
    rw [back] at this
    obtain ⟨w, g, ew⟩ := search_ok hp hq qp b f n (l+1) v (by omega) lv ev this
    exact ⟨w, g, fun i hi => ew i (by omega)⟩

/-- Every word of `q+n` letters that is left for `p` is `good`, for the windows of `q = p/2+1` letters.
-/
private def settled (p n : Nat) (good : Nat → Bool) : Bool :=
  checkMask (search good (both p (p/2+1)) ((table p (p/2+1)).2 % 2^2^(p/2+1)) p (p/2+1) n (p/2+1))
    (p/2+1) 0 (both p (p/2+1))

private theorem settled_ok {p n : Nat} {good : Nat → Bool} (h : settled p n good = true) (hp : 1 < p)
    {d : Nat → Bool} (b : ∀ t, lane d p t = true ∧ lane d (p+1) t = d (t+p)) (s : Nat)
        (hs : (p/2+1)*8 ≤ s) :
    ∃ u, good u = true ∧ ∀ i, i < p/2+1+n → u.testBit i = d (s+i) := by
  have b' (t w : Nat) (hw : w < 2^(p/2+1)) (e : ∀ j, j < p/2+1 → w.testBit j = d (s+(t+j))) :
      (both p (p/2+1)).testBit w = true :=
    both_ok (by omega) (by omega) (fun t => (b t).1) (t := s+t) (by omega) hw fun j hj => by
        rw [e j hj, Nat.add_assoc]
  obtain ⟨w, hw, e⟩ := exists_bits (fun i => d (s+i)) (p/2+1)
  exact search_ok (d := fun i => d (s+i)) (by omega) (by omega) (by omega) b'
    (fun t => by rw [lane_add, (b _).2, Nat.add_assoc])
    n _ w (by omega) hw e (by
      have := checkMask_spec _ _ _ _ h w hw (b' 0 w hw fun j hj => by rw [e j hj, Nat.zero_add])
      rwa [Nat.zero_add] at this)

/-- No word is left for these `p`. Each is checked on its own, which keeps the memory low. -/
private theorem dead {p : Nat} (lt : p < 36) (ge : 18 ≤ p) (ne : p ≠ 28) :
    settled p 36 (fun _ => false) = true := by
  rcases (show p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨
      p = 27 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> decide +kernel

private theorem left28 : settled 28 36 (fun u => (List.range 4).any fun r => (List.range 5).all fun i =>
    u.testBit i == decide ((i+r)%4 ≠ 0)) = true := by decide +kernel

/-- If the lanes close after `p < 36` lanes and after every multiple of `p`, then `p = 14` or `p = 28`,
and after 120 letters the first lane reads black, black, black, white again and again. -/
theorem closing {d : Nat → Bool} {p : Nat} (hp : 0 < p) (lt : p < 36)
    (e : ∀ k t, lane d (k*p) t = true ∧ lane d (k*p+1) t = d (t+k*p)) :
    (p = 14 ∨ p = 28) ∧ ∃ r, ∀ t, 120 ≤ t → d t = decide ((t+r)%4 ≠ 0) := by
  have c : p = 14 ∨ p = 28 := Decidable.byContradiction fun c => by
    have : ∀ p, p < 36 → 0 < p → ¬ (p = 14 ∨ p = 28) → ∃ k, k < 19 ∧ 18 ≤ k*p ∧ k*p < 36 ∧
      k*p ≠ 28 := by
      decide +kernel
    obtain ⟨k, -, x, y, z⟩ := this p lt hp c
    obtain ⟨u, g, -⟩ := settled_ok (dead y x z) (by omega) (e k) _ (Nat.le_refl _)
    simp at g
  refine ⟨c, ?_⟩
  have e28 : ∀ t, lane d 28 t = true ∧ lane d 29 t = d (t+28) := by
    rcases c with rfl | rfl
    · exact e 2
    · exact e 1
  have near (s : Nat) : ∃ r, ∀ i, i < 5 → d (s+120+i) = decide ((i+r)%4 ≠ 0) := by
    obtain ⟨u, g, f⟩ := settled_ok left28 (by omega) e28 (s+120) (by omega)
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at g
    obtain ⟨r, -, g⟩ := g
    exact ⟨r, fun i hi => by rw [← g i hi, f i (by omega)]⟩
  obtain ⟨r, h⟩ := near 0
  have all : ∀ s i, i < 5 → d (s+120+i) = decide ((s+i+r)%4 ≠ 0) := fun s => by
    induction s with
    | zero => simpa using h
    | succ s ih =>
      obtain ⟨r', h'⟩ := near (s+1)
      have same : ∀ a, a < 4 → ∀ b, b < 4 → (∀ i, i < 4 →
          decide ((i+a)%4 ≠ 0) = decide ((i+b)%4 ≠ 0)) → a = b := by decide +kernel
      have := same (r'%4) (by omega) ((s+1+r)%4) (by omega) fun i hi => by
        have a := h' i (by omega)
        rw [show s+1+120+i = s+120+(i+1) by omega, ih (i+1) (by omega)] at a
        rw [Nat.add_mod_mod, Nat.add_mod_mod, ← a]
        congr 2; omega
      intro i hi
      rw [h' i hi]
      congr 2; omega
  refine ⟨r, fun t ht => ?_⟩
  have := all (t-120) 0 (by omega)
  rwa [show t-120+120+0 = t by omega, show (t-120+0+r)%4 = (t+r)%4 by omega] at this

end Rule30LaneSearch

/-!
# Repeating pairs of columns beside a black diagonal

Let a diagonal that moves west one cell a tick be black from some tick on, for example the western edge
of a finite row in a white sea, or the last cell of a row that grows west by one cell a tick. Columns
are counted from a wall at place `0` to the west. The wall may do anything.

* `never_constant`: no column from the second on is ever constant from some tick on.
* `no_pair_of_two`: if the next diagonal outside has the period one or two from some tick on, two
  neighbouring columns never repeat together, whatever the period. For a white outside this is Jen's
  theorem for neighbours.
* `pair_below_36`: if two neighbouring columns repeat together after `p < 36` ticks, then `p = 14` or
  `p = 28`, and from the onset all columns at or west of the pair, except the wall and its first
  neighbour, show one pattern, which reads the word `Q` of 28 letters from east to west and moves six
  letters a tick.
* `beside_wall`: if the wall has one colour from some tick on, no other column has, and two neighbouring
  columns, at any distance from the wall, repeat together after 36 ticks at the earliest. Only the cells
  between the wall and the black diagonal have to obey the rule.
* `wall_36`: beside a wall of either colour there is such a row in which every column repeats after 36
  ticks. Away from the wall it is the tile `Rule30WhiteDiagonalSearch.tile36`.
-/

namespace Rule30BlackDiagonal

open Rule30AutomaticBridge (eq_of_mod_eq)
open Rule30Jen (periodic_mul)
open Rule30LaneSearch (lane lane_congr lane_of_two closing)
open Rule30WhiteDiagonalSearch (tile36 tile36_rule)

/-- `s t j` is the cell `j` places west of a wall at the tick `t`. All cells west of the wall obey the
rule. -/
def West (s : Nat → Nat → Bool) : Prop := ∀ t j, s (t+1) (j+1) = xor (s t (j+2)) (s t (j+1) || s t j)

/-- From the tick `S` on the columns `b` and `b+1` repeat after `p` ticks. -/
def Pair (s : Nat → Nat → Bool) (b S p : Nat) : Prop :=
  ∀ t, S ≤ t → s (t+p) b = s t b ∧ s (t+p) (b+1) = s t (b+1)

/-- The word `1001111110000011000101101100` again and again, read from east to west. -/
def Q (i : Int) : Bool := Nat.testBit 57197049 (i%28).toNat

/-- The letter depends on the place modulo 28 only. -/
theorem Q_congr {i j : Int} (h : i%28 = j%28) : Q i = Q j := by rw [Q, Q, h]

/-- In the next row the word stands six letters on. -/
theorem Q_rule (i : Int) : Q (i+7) = xor (Q (i+2)) (Q (i+1) || Q i) := by
  have key : ∀ n : Nat, n < 28 → Q (n+7) = xor (Q (n+2)) (Q (n+1) || Q n) := by decide +kernel
  obtain ⟨n, hn, e⟩ : ∃ n : Nat, n < 28 ∧ i%28 = n%28 := ⟨(i%28).toNat, by omega, by omega⟩
  rw [Q_congr (i := i+7) (j := n+7) (by omega), Q_congr (i := i+2) (j := n+2) (by omega),
    Q_congr (i := i+1) (j := n+1) (by omega), Q_congr (i := i) (j := n) e, key n hn]

variable {s : Nat → Nat → Bool} {a b p S T W n : Nat}

private theorem outer (h : West s) (t j : Nat) :
    s t (j+2) = xor (s (t+1) (j+1)) (s t (j+1) || s t j) := by
  rw [h t j, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### The diagonals outside the black one -/

private theorem lanes (h : West s) (o : ∀ t, s (T+t) (a+t) = true) : ∀ k t,
    s (T+t) (a+t+k) = lane (fun i => s (T+i) (a+i+1)) k t
  | 0, t => o t
  | 1, t => rfl
  | k+2, t => by
    rw [← Nat.add_assoc, outer h, lane, ← lanes h o k t, ← lanes h o (k+1) t, ← lanes h o k (t+1),
      Bool.or_comm, show a+(t+1)+k = a+t+k+1 by omega]
    rfl

/-- If two neighbouring columns repeat, all columns farther west do. -/
theorem pair_west (h : West s) (e : Pair s b S p) : ∀ j t, S ≤ t → s (t+p) (b+j) = s t (b+j)
  | 0, t, ht => (e t ht).1
  | 1, t, ht => (e t ht).2
  | j+2, t, ht => by
    have x := pair_west h e (j+1) (t+1) (by omega)
    rw [Nat.add_right_comm] at x
    rw [← Nat.add_assoc, outer h, outer h t, Nat.add_assoc b j 1, x, pair_west h e (j+1) t ht,
      pair_west h e j t ht]

/-- The lanes close after every multiple of the period. -/
private theorem closes (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (e : Pair s b S p) (k i : Nat) :
    lane (fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (k*p) i = true ∧
    lane (fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (k*p+1) i =
      s (T+(S+b)+(i+k*p)) (a+(S+b)+(i+k*p)+1) := by
  have o' (t : Nat) : s (T+(S+b)+t) (a+(S+b)+t) = true := by
    rw [Nat.add_assoc, Nat.add_assoc a]; exact o _
  have back (j : Nat) : s (T+(S+b)+i+k*p) (a+(S+b)+i+j) = s (T+(S+b)+i) (a+(S+b)+i+j) := by
    have := periodic_mul (f := fun t => s t (b+(a+S+i+j))) (pair_west h e _) k (T+(S+b)+i) (by omega)
    rwa [show b+(a+S+i+j) = a+(S+b)+i+j by omega] at this
  rw [← lanes h o', ← lanes h o', ← back, ← back]
  constructor
  · rw [Nat.add_assoc, Nat.add_assoc (a+(S+b))]; exact o' _
  · rw [Nat.add_assoc, ← Nat.add_assoc (a+(S+b)+i), Nat.add_assoc (a+(S+b))]

private theorem no_constant_pair (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (e : Pair s b S 1) :
    False := by
  have x := (closes h o e 1 0).1
  have y := (closes h o e 2 0).1
  rw [show 2*1 = 0+2 from rfl, lane] at y
  simp [lane] at y

/-- Beside a black diagonal no column from the second on is ever constant from some tick on. On the
whole line this is every column, since the wall may stand anywhere east of it. -/
theorem never_constant (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (b S : Nat) (c : Bool) :
    ∃ t, S ≤ t ∧ s t (b+2) ≠ c := by
  refine Classical.byContradiction fun n => ?_
  have all (t : Nat) (ht : S ≤ t) : s t (b+2) = c := Decidable.byContradiction fun e => n ⟨t, ht, e⟩
  cases c with
  | true =>
    have west (t : Nat) (ht : S ≤ t) : s t (b+2+1) = false := by
      have := h t (b+1)
      rw [all _ (by omega), all t ht] at this
      simpa using this
    exact no_constant_pair h o (b := b+2) (S := S) fun t ht =>
      ⟨by rw [all _ (by omega), all t ht], by rw [west _ (by omega), west t ht]⟩
  | false =>
    obtain ⟨U, c, k⟩ := Rule30Prize.eventually_const_of_mono (f := fun t => s t (b+1)) (T := S)
      fun t ht e => by
      have := h t b
      rw [all t ht, show s t (b+1) = true from e] at this
      simpa using this
    exact no_constant_pair h o (b := b+1) (S := S+U) fun t ht =>
      ⟨by rw [k _ (by omega), k t (by omega)], by rw [all _ (by omega), all t (by omega)]⟩

/-- If the diagonal outside the black one has the period one or two from some tick on, two neighbouring
columns never repeat together, whatever the period. -/
theorem no_pair_of_two (h : West s) (o : ∀ t, s (T+t) (a+t) = true)
    (two : ∀ t, W ≤ t → s (T+t+2) (a+t+3) = s (T+t) (a+t+1)) (b S p : Nat) (hp : 0 < p) :
    ¬ Pair s b S p := by
  intro e
  have l := lane_of_two (d := fun i => s (T+(S+b)+i) (a+(S+b)+i+1)) (T := W) (fun t ht => by
    have := two (S+b+t) (by omega)
    rwa [show T+(S+b+t)+2 = T+(S+b)+(t+2) by omega, show a+(S+b+t)+3 = a+(S+b)+(t+2)+1 by omega,
      show T+(S+b+t) = T+(S+b)+t by omega, show a+(S+b+t)+1 = a+(S+b)+t+1 by omega] at this)
    (5*p-5) W (Nat.le_refl _)
  rw [show 5*p-5+5 = 5*p by omega, (closes h o e 5 W).1] at l
  cases l

/-! ### One letter at a time to the east -/

/-- Two columns with the word stand west of the columns `x` and `y`, whose cells at the tick `n` are
given. In each continuation something goes wrong within `f` ticks, or else `x` has its letter of the
word at the tick `m`. -/
private def held (q m : Nat) : Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _ => false
  | f+1, n, x, y => (n == m && x == Q (q+6*n)) || Q (q+6*n+7) != xor (Q (q+6*n+2)) (Q (q+6*n+1) || x) ||
      [false, true].all fun z => held q m f (n+1) (xor (Q (q+6*n+1)) (x || y)) (xor x (y || z))

private theorem held_ok {q m : Nat} {x y z : Nat → Bool}
    (e : ∀ n : Nat, Q (q+6*n+7) = xor (Q (q+6*n+2)) (Q (q+6*n+1) || x n))
    (ex : ∀ n : Nat, x (n+1) = xor (Q (q+6*n+1)) (x n || y n))
    (ey : ∀ n, y (n+1) = xor (x n) (y n || z n)) :
    ∀ f n, held q m f n (x n) (y n) = true → x m = Q (q+6*m)
  | f+1, n, h => by
    simp only [held, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
    rcases h with (⟨r, h⟩ | h) | h
    · rw [← r, h]
    · exact absurd (e n) h
    · have := h (z n) (by cases z n <;> simp)
      rw [← ex, ← ey] at this
      exact held_ok e ex ey f (n+1) this

/-- How long the next column may differ, if two columns have the word from a tick on at which it should
read the letter `q`. -/
def wait (q : Int) : Nat := if q%28 = 23 then 1 else if q%28 = 0 ∨ 23 < q%28 then 0 else 2

private theorem wait_le (q : Int) : wait q ≤ 2 := by unfold wait; split <;> (try split) <;> omega

/-- If two neighbouring columns read the word from the tick `u` on, the next column to the east does so
too, after a wait of at most two ticks. -/
theorem next_column (h : West s) {z : Int} {j u : Nat}
    (one : ∀ t : Nat, u ≤ t → s t (j+3) = Q (z+(j+3)+6*t))
    (two : ∀ t : Nat, u ≤ t → s t (j+4) = Q (z+(j+4)+6*t)) {t : Nat} (ht : u+wait (z+(j+2)+6*u) ≤ t) :
    s t (j+2) = Q (z+(j+2)+6*t) := by
  have check : ∀ q : Nat, q < 28 → ∀ m, m < 3 → wait q ≤ m → ∀ x y, held q m 7 0 x y = true := by
    decide +kernel
  have go (v m : Nat) (hv : u ≤ v) (hm : m < 3) (w : wait (z+(j+2)+6*v) ≤ m) :
      s (v+m) (j+2) = Q (z+(j+2)+6*(v+m:Nat)) := by
    obtain ⟨q, lq, eq⟩ : ∃ q : Nat, q < 28 ∧ (q:Int)%28 = (z+(j+2)+6*v)%28 :=
      ⟨((z+(j+2)+6*v)%28).toNat, by omega, by omega⟩
    have c (n : Nat) : s (v+n) (j+3) = Q (q+6*n+1) := by rw [one _ (by omega)]; exact Q_congr (by omega)
    have c' (n : Nat) : s (v+n) (j+4) = Q (q+6*n+2) := by
      rw [two _ (by omega)]; exact Q_congr (by omega)
    have := held_ok (q := q) (m := m) (x := fun n => s (v+n) (j+2)) (y := fun n => s (v+n) (j+1))
      (z := fun n => s (v+n) j)
      (fun n => by rw [← c, ← c', ← h (v+n) (j+2)]; exact (Q_congr (by omega)).trans (c (n+1)).symm)
      (fun n => by rw [← c]; exact h (v+n) (j+1)) (fun n => h (v+n) j) 7 0
      (check q lq m hm (by rw [wait] at w ⊢; rwa [eq]) _ _)
    exact this.trans (Q_congr (by omega))
  by_cases c : t < u+3
  · have := go u (t-u) (Nat.le_refl _) (by omega) (by omega)
    rwa [show u+(t-u) = t by omega] at this
  · have := go (t-2) 2 (by omega) (by omega) (wait_le _)
    rwa [show t-2+2 = t by omega] at this

/-! ### Periods below 36 -/

private theorem lane_word (r : Nat) :
    ∀ k i : Nat, lane (fun t => decide ((t+r)%4 ≠ 0)) k i = Q (7*(i+r)+k)
  | 0, i => by
    have key : ∀ m : Nat, m < 4 → Q (7*m) = true := by decide +kernel
    rw [lane, ← key ((i+r)%4) (by omega)]; exact Q_congr (by omega)
  | 1, i => by
    have key : ∀ m : Nat, m < 4 → decide (m ≠ 0) = Q (7*m+1) := by decide +kernel
    rw [lane, key _ (by omega)]; exact Q_congr (by omega)
  | k+2, i => by
    rw [lane, lane_word r k, lane_word r k, lane_word r (k+1),
      show (7*((i+1:Nat)+r)+k : Int) = 7*(i+r)+k+7 by omega, Q_rule,
      Bool.or_comm (Q _), Bool.xor_assoc, show (7*(i+r)+(k+1:Nat) : Int) = 7*(i+r)+k+1 by omega,
      Bool.xor_self, Bool.xor_false]
    exact Q_congr (by omega)

/-- If two neighbouring columns beside a black diagonal repeat together after `p < 36` ticks, then
`p = 14` or `p = 28`. From the tick on at which the repetition starts, they and all columns farther west
read the word `Q`, which moves six letters a tick. Only the wall and its neighbour are left out. -/
theorem pair_below_36 (h : West s) (o : ∀ t, s (T+t) (a+t) = true) (hp : 0 < p) (lt : p < 36)
    (e : Pair s b S p) :
    (p = 14 ∨ p = 28) ∧
      ∃ z : Int, ∀ t : Nat, S ≤ t → ∀ j : Nat, b ≤ j → 2 ≤ j → s t j = Q (z+j+6*t) := by
  obtain ⟨c, r, hr⟩ := closing hp lt (closes h o e)
  refine ⟨c, 7*r-6*T-7*(S+b:Nat)-a, ?_⟩
  have per (j : Nat) (hj : b ≤ j) (t : Nat) (ht : S ≤ t) : s (t+28) j = s t j := by
    have := pair_west h e (j-b)
    rw [show b+(j-b) = j by omega] at this
    rcases c with rfl | rfl
    · rw [show t+28 = t+14+14 by omega, this _ (by omega), this t ht]
    · exact this t ht
  have far (t : Nat) (ht : S ≤ t) (j : Nat) (hj : a+(S+b)+150 ≤ j) :
      s t j = Q (7*r-6*T-7*(S+b:Nat)-a+j+6*t) := by
    obtain ⟨i, l, l', m⟩ : ∃ i, 120 ≤ i ∧ i < 148 ∧ t%28 = (T+(S+b)+i)%28 :=
      ⟨120+(t+28*(T+S+b+120)-(T+S+b+120))%28, by omega⟩
    have v := lanes h (T := T+(S+b)) (a := a+(S+b))
      (fun t => by rw [Nat.add_assoc, Nat.add_assoc a]; exact o _) (j-(a+(S+b)+i)) i
    rw [show a+(S+b)+i+(j-(a+(S+b)+i)) = j by omega,
      lane_congr (d' := fun t => decide ((t+r)%4 ≠ 0)) _ i i fun n _ => hr _ (by omega),
      lane_word] at v
    rw [eq_of_mod_eq (f := fun t => s t j) (per j (by omega)) ht (show S ≤ T+(S+b)+i by omega) m, v]
    exact Q_congr (by omega)
  have all (n : Nat) : ∀ t : Nat, S ≤ t → ∀ j : Nat, b ≤ j → 2 ≤ j → a+(S+b)+150 ≤ j+n →
      s t j = Q (7*r-6*T-7*(S+b:Nat)-a+j+6*t) := by
    induction n with
    | zero => exact fun t ht j _ _ hj => far t ht j hj
    | succ n ih =>
      intro t ht j hb hj hn
      obtain ⟨j, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
      rw [← per _ hb t ht]
      refine (next_column h (z := 7*r-6*T-7*(S+b:Nat)-a) (u := t) (t := t+28) (fun v hv => ?_)
        (fun v hv => ?_)
        (Nat.le_trans (Nat.add_le_add_left (wait_le _) t) (by omega))).trans (Q_congr (by omega))
      · exact ih v (by omega) (j+3) (by omega) (by omega) (by omega)
      · exact ih v (by omega) (j+4) (by omega) (by omega) (by omega)
  exact fun t ht j hb hj => all _ t ht j hb hj (Nat.le_add_left _ _)

/-! ### Rows between a wall and a black diagonal -/

/-- A row that grows west by a black cell a tick: `s t 0` is the wall, `s t (n+t)` the last cell, and
the cells strictly between them obey the rule. -/
structure Grows (n : Nat) (s : Nat → Nat → Bool) : Prop where
  last : ∀ t, s t (n+t) = true
  rule : ∀ t j, j+1 < n+t → s (t+1) (j+1) = xor (s t (j+2)) (s t (j+1) || s t j)

/-- The cells that two columns determine to the west. -/
private def out (s : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, t => s t 0
  | 1, t => s t 1
  | j+2, t => xor (out s (j+1) (t+1)) (out s (j+1) t || out s j t)

private theorem out_ok (h : Grows n s) : ∀ j t, j ≤ n+t → out s j t = s t j
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | j+2, t, hj => by
    rw [out, out_ok h (j+1) (t+1) (by omega), out_ok h (j+1) t (by omega), out_ok h j t (by omega),
      h.rule t j (by omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- A column with the word, which should read the letter `q`, goes on for `n` ticks beside a column with
the cell `x` that stands beside a wall of the colour `w`. -/
private def lasts (w : Bool) : Nat → Nat → Bool → Bool
  | 0, _, _ => true
  | n+1, q, x => Q (q+6) == xor (Q (q+1)) (Q q || x) && lasts w n (q+6) (xor (Q q) (x || w))

/-- If the wall has one colour from some tick on, no other column has, and no two neighbouring columns
repeat together after fewer than 36 ticks. -/
theorem beside_wall (h : Grows n s) {w : Bool} (wall : ∀ t, W ≤ t → s t 0 = w) :
    (∀ b S c, ∃ t, S ≤ t ∧ s t (b+1) ≠ c) ∧ ∀ b S p, 0 < p → Pair s b S p → 36 ≤ p := by
  have west : West fun t j => out s j t := fun t j => by
    change _ = xor (xor _ _) _
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have o (t : Nat) : out s (n+t) (0+t) = true := by
    rw [Nat.zero_add, out_ok h _ _ (Nat.le_refl _), h.last]
  have pairs (b S p : Nat) (hp : 0 < p) (e : Pair s b S p) : 36 ≤ p := by
    refine Nat.le_of_not_lt fun lt => ?_
    obtain ⟨-, z, all⟩ := pair_below_36 (s := fun t j => out s j t) west o hp lt (b := b) (S := S+b+1)
      fun t ht => by
      simp only [out_ok h b t (by omega), out_ok h b (t+p) (by omega), out_ok h (b+1) t (by omega),
        out_ok h (b+1) (t+p) (by omega)]
      exact e t (by omega)
    have near (k : Nat) : ∀ t : Nat, S+b+1+2*k ≤ t → ∀ j : Nat, 2 ≤ j → b ≤ j+k →
        out s j t = Q (z+j+6*t) := by
      induction k with
      | zero => exact fun t ht j hj hb => all t ht j hb hj
      | succ k ih =>
        intro t ht j hj hb
        obtain ⟨j, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
        exact next_column (s := fun t j => out s j t) west (u := S+b+1+2*k)
          (fun v hv => ih v hv (j+3) (by omega) (by omega))
          (fun v hv => ih v hv (j+4) (by omega) (by omega))
          (Nat.le_trans (Nat.add_le_add_left (wait_le _) _) (by omega))
    have check : ∀ w, ∀ q, q < 28 → ∀ x, lasts w 11 q x = false := by decide +kernel
    have go (m : Nat) : ∀ (t q : Nat), S+b+1+2*b+W ≤ t → (q:Int)%28 = (z+2+6*t)%28 →
        lasts w m q (s t 1) = true := by
      induction m with
      | zero => exact fun _ _ _ _ => rfl
      | succ m ih =>
        intro t q ht hq
        have u := near b t (by omega) 2 (by omega) (by omega)
        have v := near b t (by omega) 3 (by omega) (by omega)
        have u' := near b (t+1) (by omega) 2 (by omega) (by omega)
        have l := west t 1
        have l' := west t 0
        simp only [Nat.reduceAdd, Nat.zero_add] at l l'
        rw [u, v, u'] at l
        rw [u, show out s 0 t = w from wall t (by omega)] at l'
        rw [lasts, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rw [show s t 1 = out s 1 t from rfl,
            Q_congr (i := q+6) (j := z+(2:Nat)+6*(t+1:Nat)) (by omega), l,
            Q_congr (i := q+1) (j := z+(3:Nat)+6*t) (by omega),
            Q_congr (i := q) (j := z+(2:Nat)+6*t) (by omega)]
        · rw [show xor (Q q) (s t 1 || w) = s (t+1) 1 by
            rw [Q_congr (i := q) (j := z+(2:Nat)+6*t) (by omega)]; exact l'.symm]
          exact ih (t+1) (q+6) (by omega) (by omega)
    have := go 11 (S+b+1+2*b+W) ((z+2+6*(S+b+1+2*b+W:Nat))%28).toNat (Nat.le_refl _) (by omega)
    rw [check w _ (by omega)] at this
    cases this
  refine ⟨fun b S c => ?_, pairs⟩
  cases b with
  | zero =>
    refine Classical.byContradiction fun no => ?_
    have all (t : Nat) (ht : S ≤ t) : s t 1 = c := Decidable.byContradiction fun e => no ⟨t, ht, e⟩
    have := pairs 0 (S+W) 1 (by omega) fun t ht =>
      ⟨by rw [wall _ (by omega), wall t (by omega)], by rw [all _ (by omega), all t (by omega)]⟩
    omega
  | succ b =>
    obtain ⟨t, ht, e⟩ := never_constant (s := fun t j => out s j t) west o b (S+b+2) c
    exact ⟨t, by omega, by rwa [← out_ok h (b+2) t (by omega)]⟩

/-! ### Rows with the period 36 -/

/-- The columns `j` and `j+1` beside a wall of the colour `w`, as words of 36 ticks. -/
private def words (w : Bool) : Nat → Nat × Nat
  | 0 => (if w then 2^36-1 else 0, if w then 58508992780 else 32592866161)
  | j+1 => ((words w j).2, ((words w j).2/2+(words w j).2%2*2^35) ^^^ ((words w j).1 ||| (words w j).2))

/-- A growing row that repeats after 36 ticks. From the place 24 on it is a tile. -/
private def row (w : Bool) (t j : Nat) : Bool :=
  if j < 24 then (words w j).1.testBit (t%36) else tile36 t ((if w then 11 else 20)-j)

private theorem row_congr (w : Bool) {t u : Nat} (j : Nat) (h : t%36 = u%36) :
    row w t j = row w u j := by
  unfold row tile36
  rw [h, show ((t:Int)+((if w then 11 else 20)-j))%36 = (u+((if w then 11 else 20)-j))%36 by omega,
    show t%3 = u%3 by omega]

/-- Beside a wall of either colour there is a growing row all of whose columns repeat after 36 ticks. -/
theorem wall_36 (w : Bool) : ∃ n s, Grows n s ∧ (∀ t, s t 0 = w) ∧ ∀ t j, s (t+36) j = s t j := by
  refine ⟨if w then 9 else 18, row w, ⟨fun t => ?_, fun t j _ => ?_⟩, fun t => ?_,
    fun t j => row_congr w j (by omega)⟩
  · have key : ∀ w : Bool, ∀ t, t < 15 → row w t ((if w then 9 else 18)+t) = true := by decide +kernel
    by_cases c : t < 15
    · exact key w t c
    · have edge : ∀ r, r < 3 → Nat.testBit 0x6f2b8c3d8dac7515f0b59ce29e8 (3*2+r) = true := by
        decide +kernel
      rw [row, ite_eq_right (by split <;> omega), tile36, ← edge (t%3) (by omega)]
      congr 2; split <;> omega
  · by_cases c : j < 24
    · have key : ∀ w, ∀ t, t < 36 → ∀ j, j < 24 →
          row w (t+1) (j+1) = xor (row w t (j+2)) (row w t (j+1) || row w t j) := by decide +kernel
      have := key w (t%36) (by omega) j c
      rwa [row_congr w (t := t%36+1) (u := t+1) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega),
        row_congr w (t := t%36) (u := t) _ (by omega)] at this
    · have far (t i : Nat) (hi : 24 ≤ i) : row w t i = tile36 t ((if w then 11 else 20)-i) :=
        ite_eq_right (by omega)
      have := tile36_rule t ((if w then 11 else 20)-(j+1:Nat))
      rwa [show ((if w then 11 else 20)-(j+1:Nat)-1 : Int) = (if w then 11 else 20)-(j+2:Nat) by omega,
        show ((if w then 11 else 20)-(j+1:Nat)+1 : Int) = (if w then 11 else 20)-j by omega,
        ← far _ _ (by omega), ← far _ _ (by omega), ← far _ _ (by omega), ← far _ _ (by omega)] at this
  · have key : ∀ w, ∀ t, t < 36 → row w t 0 = w := by decide +kernel
    rw [row_congr w (u := t%36) 0 (by omega), key w _ (by omega)]

end Rule30BlackDiagonal

/-!
# Histories in which two neighbouring columns repeat after fewer than 36 ticks

Take a Rule 30 history of the whole line in which a diagonal that moves west one cell a tick is black
from some tick on. Let two neighbouring columns repeat together after fewer than 36 ticks. Then from the
first tick on the history is the `tile`, in which every row reads the word `Rule30BlackDiagonal.Q` from
east to west, or it is this tile up to one cell in every row, the first wrong one. That cell moves in
one of three ways: six cells a tick, or three and nine cells in turn, beginning with either
(`short_iff`).

* `motions_exist`: there are histories with each of the three motions.
* `onset`: in all these histories two neighbouring columns repeat from a tick on, with some positive
  period, just when the row at that tick is right up to them.
* `periodic_right`: if the first row is periodic from some cell on to the east, there is no wrong cell
  at all.

Behind the three motions stands one table. Count the cells from a place that moves six cells a tick,
with all cells west of it right in every row. A row and the two unknown cells at the east end of a
window determine the row before, so 38 cells of a row are one of fewer and fewer words the more rows
come after it: one of 14 after ten ticks (`stage`). In these words the first wrong cell stands at place
19 or 22, or the first 28 cells are right, and the row before has it at place 22 or 19, or has 28 right
cells too (`turn`).
-/

namespace Rule30ShortPairs

open Rule30Jen (rule periodic_mul)
open Rule30Realization (evol)
open Rule30HealingBound (IsR30Z)
open Rule30CenterLayer (exists_bits)
open Rule30BlackDiagonal

/-- The history with the word `Q` in every row, read from east to west. It moves six cells a tick. -/
def tile (z : Int) (t : Nat) (i : Int) : Bool := Q (z-i+6*t)

/-- From the tick `S` on the column `c` and its western neighbour repeat after `p` ticks. -/
def Repeat (x : Nat → Int → Bool) (c : Int) (S p : Nat) : Prop :=
  ∀ t, S ≤ t → x (t+p) c = x t c ∧ x (t+p) (c-1) = x t (c-1)

/-- In the row at the tick `t` the first cell that differs from the tile is `d`. -/
def First (x : Nat → Int → Bool) (z : Int) (t : Nat) (d : Int) : Prop :=
  (∀ i, i < d → x t i = tile z t i) ∧ x t d ≠ tile z t d

/-- Every row has a first wrong cell. It starts at `d` and moves six cells a tick, or `6+δ` and `6-δ`
cells in turn. -/
def Moves (x : Nat → Int → Bool) (z d δ : Int) : Prop :=
  ∀ t : Nat, First x z t (d+6*t+if t%2 = 0 then 0 else δ)

/-- The whole tile, or the tile up to a first wrong cell with one of the three motions. -/
def Copy (x : Nat → Int → Bool) (z : Int) : Prop :=
  (∀ t i, x t i = tile z t i) ∨ ∃ d δ, (δ = 0 ∨ δ = 3 ∨ δ = -3) ∧ Moves x z d δ

/-! ### One row and the row before -/

/-- The word of a row, counted from a place at which it should read the letter 14. -/
private def B (j : Int) : Bool := Q (14-j)

private theorem B_rule (j : Int) : B j = xor (B (j-5)) (B (j+1) || B (j+2)) := by
  have := Q_rule (12-j)
  rw [B, B, B, B, show 14-(j-5) = 12-j+7 by omega, show 14-(j+1) = 12-j+1 by omega,
    show 14-(j+2) = 12-j by omega, this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  congr 1; omega

/-- `w` is the row after `v`, counted from a place six cells farther east. -/
private def Next (v w : Int → Bool) : Prop := ∀ j, w j = xor (v (j+5)) (v (j+6) || v (j+7))

/-- The cells of a row that are known from `k` cells of the next row, in `C`, and from its last cells,
in `P`. -/
private def par (C : Nat) : Nat → Nat → Nat
  | 0, P => P
  | k+1, P => par C k (2*P+(xor (C.testBit k) (P.testBit 0 || P.testBit 1)).toNat)

private theorem par_ok {v w : Int → Bool} (h : Next v w) (m : Int) {C : Nat} : ∀ k l P, 2 ≤ l →
    (∀ i : Nat, i < k → C.testBit i = w (m+i)) → (∀ i : Nat, i < l → P.testBit i = v (m+5+k+i)) →
    ∀ i : Nat, i < k+l → (par C k P).testBit i = v (m+5+i)
  | 0, l, P, _, _, hP, i, hi => by rw [par, hP i (by omega)]; congr 1; omega
  | k+1, l, P, hl, hC, hP, i, hi => by
    refine par_ok h m k (l+1) _ (by omega) (fun i hi => hC i (by omega)) (fun i hi => ?_) i (by omega)
    have e : xor (C.testBit k) (P.testBit 0 || P.testBit 1) = v (m+5+k) := by
      rw [hC k (by omega), hP 0 (by omega), hP 1 (by omega), h, show m+k+5 = m+5+k by omega,
        show m+k+6 = m+5+(k+1:Nat)+(0:Nat) by omega,
        show m+k+7 = m+5+(k+1:Nat)+(1:Nat) by omega, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have l1 := Bool.toNat_le (v (m+5+k))
    rw [e]
    cases i with
    | zero => rw [Nat.testBit_zero]; cases c : v (m+5+k) <;> simp [c]
    | succ i =>
      rw [Nat.testBit_succ, show (2*P+(v (m+5+k)).toNat)/2 = P by omega, hP i (by omega)]
      congr 1; omega

/-- If the next row is right up to the cut, so is this row. -/
private theorem back_west {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j) :
    ∀ j, j < 0 → v j = B j := by
  have key : ∀ P, P < 4 → (par 69 7 P).testBit 0 = B (-2) ∧ (par 69 7 P).testBit 1 = B (-1) := by
    decide +kernel
  have bits : ∀ i : Nat, i < 7 → Nat.testBit 69 i = B (-7+i) := by decide +kernel
  obtain ⟨P, hP, e⟩ := exists_bits (fun i => v (-7+5+(7:Nat)+i)) 2
  have r := par_ok h (-7) 7 2 P (by omega) (fun i hi => by rw [bits i hi, west _ (by omega)]) e
  have k := key P hP
  have all (n : Nat) : v (-1-n) = B (-1-n) ∧ v (-1-(n+1:Nat)) = B (-1-(n+1:Nat)) := by
    induction n with
    | zero => exact ⟨(r 1 (by omega)).symm.trans k.2, (r 0 (by omega)).symm.trans k.1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := h (-1-(n+1+1:Nat)-5)
      rw [west _ (by omega), show (-1-(n+1+1:Nat)-5+5 : Int) = -1-(n+1+1:Nat) by omega,
        show (-1-(n+1+1:Nat)-5+6 : Int) = -1-(n+1:Nat) by omega,
        show (-1-(n+1+1:Nat)-5+7 : Int) = -1-n by omega, ih.1, ih.2] at this
      rw [B_rule, this, show (-1-(n+1+1:Nat)+1 : Int) = -1-(n+1:Nat) by omega,
        show (-1-(n+1+1:Nat)+2 : Int) = -1-n by omega,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  intro j hj
  have := (all (-1-j).toNat).1
  rwa [show (-1-((-1-j).toNat:Nat) : Int) = j by omega] at this

/-- If the first cell after the cut is wrong in the next row, it is wrong in this row. -/
private theorem back_zero {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j)
    (e : w 0 = false) : v 0 = false := by
  have key : ∀ P, P < 4 → (par 17 6 P).testBit 0 = false := by decide +kernel
  have bits : ∀ i : Nat, i < 5 → Nat.testBit 17 i = B (-5+i) := by decide +kernel
  obtain ⟨P, hP, f⟩ := exists_bits (fun i => v (-5+5+(6:Nat)+i)) 2
  have r := par_ok h (-5) 6 2 P (by omega) (fun i hi => by
    by_cases c : i = 5
    · subst c; exact (show Nat.testBit 17 5 = false by decide).trans e.symm
    · rw [bits i (by omega), west _ (by omega)]) f 0 (by omega)
  exact r.symm.trans (key P hP)

/-! ### The table -/

/-- So many cells after the cut are in the words of `stage n`. -/
private def len (n : Nat) : Nat := min (7*n) 38

/-- The cells after the cut, if it is right up to the cut in this row and in the `n` rows after it, and
the first cell after the cut is right too. Nothing is known about the last of these rows east of the
cut. -/
private def stage : Nat → List Nat
  | 0 => [0]
  | n+1 => (((stage n).flatMap fun w => [0, 1, 2, 3].map fun P =>
      par (17+32*w) (len n+5) P % 2^38).filter (·%2 == 1)).eraseDups

private theorem read_par {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j) {W l : Nat}
    (e : ∀ j : Nat, j < l → W.testBit j = w j) :
    ∃ P ∈ [0, 1, 2, 3], ∀ j : Nat, j < l+7 → (par (17+32*W) (l+5) P).testBit j = v j := by
  have bits : ∀ i : Nat, i < 5 → Nat.testBit 17 i = B (-5+i) := by decide +kernel
  obtain ⟨P, hP, f⟩ := exists_bits (fun i => v (-5+5+(l+5:Nat)+i)) 2
  refine ⟨P, by simp; omega, fun j hj => ?_⟩
  have r := par_ok h (-5) (C := 17+32*W) (l+5) 2 P (by omega) (fun i hi => ?_) f j (by omega)
  · rw [r]; congr 1; omega
  · by_cases c : i < 5
    · rw [west _ (by omega), ← bits i c, Nat.add_comm, show 32 = 2^5 from rfl,
        Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_left c]
    · rw [Nat.add_comm, show 32 = 2^5 from rfl, Nat.testBit_two_pow_mul_add _ (by omega),
        ite_eq_right c, e _ (by omega)]
      congr 1; omega

private theorem stage_ok {u : Nat → Int → Bool} (h : ∀ t, Next (u t) (u (t+1)))
    (west : ∀ t j, j < 0 → u t j = B j) {T : Nat} (e : ∀ t, T ≤ t → u t 0 = true) :
    ∀ n t, T ≤ t → ∃ w ∈ stage n, ∀ j : Nat, j < len n → w.testBit j = u t j
  | 0, t, _ => ⟨0, by simp [stage], fun j hj => by simp [len] at hj⟩
  | n+1, t, ht => by
    obtain ⟨w, hw, f⟩ := stage_ok h west e n (t+1) (by omega)
    obtain ⟨P, hP, g⟩ := read_par (h t) (west _) f
    have cut (j : Nat) (hj : j < len (n+1)) : (par (17+32*w) (len n+5) P % 2^38).testBit j = u t j := by
      rw [len] at hj
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), g j (by rw [len]; omega)]; rfl
    refine ⟨_, ?_, cut⟩
    have odd := cut 0 (by rw [len]; omega)
    rw [Nat.testBit_zero, show ((0:Nat):Int) = 0 from rfl, e t ht, decide_eq_true_eq] at odd
    rw [stage, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
    exact ⟨⟨w, hw, List.mem_map.2 ⟨P, hP, rfl⟩⟩, by simpa using odd⟩

/-- The first wrong cell of the word `w` is `o`. For `o = 28` the first 28 cells are right. -/
private def wrongAt (w o : Nat) : Bool := (w ^^^ 146165697) % 2^28 % 2^(o+1) == 2^o % 2^28

private theorem wrongAt_ok {w o : Nat} {v : Int → Bool} (ho : o ≤ 28) (h : wrongAt w o = true)
    (e : ∀ j : Nat, j < 38 → w.testBit j = v j) :
    (∀ j : Nat, j < o → v j = B j) ∧ (o < 28 → v o ≠ B o) := by
  have bits : ∀ j : Nat, j < 28 → Nat.testBit 146165697 j = B j := by decide +kernel
  have r (j : Nat) (hj : j < 28) (l : j < o+1) : xor (v j) (B j) = decide (o = j) := by
    have := congrArg (Nat.testBit · j) (eq_of_beq h)
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_true hj,
      decide_eq_true l, Bool.true_and, e j (by omega), bits j hj] using this
  constructor
  · intro j hj
    have := r j (by omega) (by omega)
    rw [decide_eq_false (by omega)] at this
    revert this; cases v j <;> cases B j <;> simp
  · intro l c
    have := r o l (by omega)
    simp [c] at this

/-- The place of the first wrong cell in the row before. -/
private def swap (o : Nat) : Nat := if o = 19 then 22 else if o = 22 then 19 else o

private theorem turn : ((stage 10).all fun w => [19, 22, 28].any fun o => wrongAt w o &&
    [0, 1, 2, 3].all fun P => wrongAt (par (17+32*w) 43 P % 2^38) (swap o) &&
        (stage 10).contains (par (17+32*w) 43 P % 2^38)) = true := by
  decide +kernel

/-! ### The three motions -/

/-- The row is right up to the cut and its first wrong cell stands at the place `o`, or its first 28
cells are right and `o = 28`. Unless `o = 0`, the first 38 cells are in the table. -/
private def Row (v : Int → Bool) (o : Nat) : Prop := (∀ j, j < 0 → v j = B j) ∧
  (o = 0 ∧ v 0 = false ∨
    o ∈ [19, 22, 28] ∧ ∃ w ∈ stage 10, wrongAt w o = true ∧ ∀ j : Nat, j < 38 → w.testBit j = v j)

private theorem Row.right {v : Int → Bool} {o : Nat} (h : Row v o) :
    o ≤ 28 ∧ (∀ j : Int, j < o → v j = B j) ∧ (o < 28 → v o ≠ B o) := by
  rcases h.2 with ⟨rfl, e⟩ | ⟨m, w, -, f, g⟩
  · exact ⟨by omega, h.1, fun _ => by rw [show ((0:Nat):Int) = 0 from rfl, e]; decide⟩
  · have l : o ≤ 28 := by simp at m; omega
    obtain ⟨a, b⟩ := wrongAt_ok l f g
    refine ⟨l, fun j hj => ?_, b⟩
    by_cases c : j < 0
    · exact h.1 j c
    · have := a j.toNat (by omega)
      rwa [show (j.toNat:Int) = j by omega] at this

private theorem Row.unique {v : Int → Bool} {o q : Nat} (h : Row v o) (k : Row v q) : o = q := by
  obtain ⟨a, b, c⟩ := h.right
  obtain ⟨a', b', c'⟩ := k.right
  rcases Nat.lt_trichotomy o q with l | l | l
  · exact absurd (b' o (by omega)) (c (by omega))
  · exact l
  · exact absurd (b q (by omega)) (c' (by omega))

private theorem Row.congr {v w : Int → Bool} {o : Nat} (h : Row v o) (e : ∀ j, j < 38 → v j = w j) :
    Row w o := by
  refine ⟨fun j hj => by rw [← e j (by omega)]; exact h.1 j hj,
    h.2.imp (fun k => ⟨k.1, by rw [← e 0 (by omega)]; exact k.2⟩) ?_⟩
  rintro ⟨m, W, hW, f, g⟩
  exact ⟨m, W, hW, f, fun j hj => by rw [g j hj, e j (by omega)]⟩

private theorem swap_swap (o : Nat) : swap (swap o) = o := by
  by_cases a : o = 19
  · subst a; rfl
  · by_cases b : o = 22
    · subst b; rfl
    · simp [swap, a, b]

private theorem turns (o t : Nat) :
    (if (t+1)%2 = 0 then o else swap o) = swap (if t%2 = 0 then o else swap o) := by
  by_cases c : t%2 = 0
  · rw [ite_eq_left c, ite_eq_right (by omega)]
  · rw [ite_eq_right c, ite_eq_left (by omega), swap_swap]

private theorem table {w : Nat} (h : w ∈ stage 10) :
    ∃ o ∈ [19, 22, 28], wrongAt w o = true ∧ ∀ P ∈ [0, 1, 2, 3],
      wrongAt (par (17+32*w) 43 P % 2^38) (swap o) = true ∧ par (17+32*w) 43 P % 2^38 ∈ stage 10 := by
  obtain ⟨o, m, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 turn w h)
  rw [Bool.and_eq_true, List.all_eq_true] at e
  exact ⟨o, m, e.1, fun P hP => by simpa using e.2 P hP⟩

/-- The row before a row of the table. -/
private theorem Row.back {v w : Int → Bool} {o : Nat} (h : Next v w) (r : Row w o) :
    Row v (swap o) := by
  refine ⟨back_west h r.1, ?_⟩
  rcases r.2 with ⟨rfl, e⟩ | ⟨-, W, hW, f, g⟩
  · exact .inl ⟨rfl, back_zero h r.1 e⟩
  · obtain ⟨q, m, f', t⟩ := table hW
    obtain rfl := r.unique ⟨r.1, .inr ⟨m, W, hW, f', g⟩⟩
    obtain ⟨P, hP, e⟩ := read_par h r.1 g
    refine .inr ⟨?_, _, (t P hP).2, (t P hP).1, fun j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
      rcases m with rfl | rfl | rfl <;> simp [swap]
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, e j (by omega)]; rfl

/-- If all rows are right up to the cut, the first wrong cell stands at one place in all of them, or at
two in turn. -/
private theorem rows {u : Nat → Int → Bool} (h : ∀ t, Next (u t) (u (t+1)))
    (west : ∀ t j, j < 0 → u t j = B j) :
    ∃ o, ∀ t, Row (u t) (if t%2 = 0 then o else swap o) := by
  have some (t : Nat) : ∃ o, Row (u t) o := by
    cases e : u t 0 with
    | false => exact ⟨0, west t, .inl ⟨rfl, e⟩⟩
    | true =>
      have later (n : Nat) : u (t+n) 0 = true := by
        induction n with
        | zero => exact e
        | succ n ih =>
          cases c : u (t+(n+1)) 0 with
          | false => rw [back_zero (h (t+n)) (west _) c] at ih; cases ih
          | true => rfl
      obtain ⟨W, hW, g⟩ := stage_ok h west (T := t) (fun v hv => by
        have := later (v-t)
        rwa [show t+(v-t) = v by omega] at this) 10 t (Nat.le_refl _)
      obtain ⟨o, m, f, -⟩ := table hW
      exact ⟨o, west t, .inr ⟨m, W, hW, f, fun j hj => g j (by simpa [len] using hj)⟩⟩
  obtain ⟨o, h0⟩ := some 0
  refine ⟨o, fun t => ?_⟩
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨q, r⟩ := some (t+1)
    have e := congrArg swap ((r.back (h t)).unique ih)
    rw [swap_swap, ← turns] at e
    rwa [e] at r

variable {x : Nat → Int → Bool} {z d δ r : Int}

private theorem tile_congr {t u : Nat} {i j : Int} (h : (z-i+6*t)%28 = (z-j+6*u)%28) :
    tile z t i = tile z u j := Q_congr h

/-- The tile obeys the rule. -/
theorem tile_rule (z : Int) : IsR30Z (tile z) := fun t i => by
  rw [rule, tile, tile, tile, tile, show z-(i-1)+6*t = z-i-1+6*t+2 by omega,
    show z-i+6*(t:Int) = z-i-1+6*t+1 by omega,
    show z-(i+1)+6*(t:Int) = z-i-1+6*t by omega, ← Q_rule]
  exact Q_congr (by omega)

private theorem tile_cut (ph : (z-r)%28 = 14) (t : Nat) (j : Int) :
    tile z t (r+6*t+j) = B j := Q_congr (by omega)

private theorem next_row (h : IsR30Z x) (r : Int) (t : Nat) :
    Next (fun j => x t (r+6*t+j)) (fun j => x (t+1) (r+6*(t+1:Nat)+j)) := fun j => by
  have := h t (r+6*(t+1:Nat)+j)
  rw [show r+6*(t+1:Nat)+j-1 = r+6*t+(j+5) by omega,
    show r+6*(t+1:Nat)+j+1 = r+6*t+(j+7) by omega] at this
  change x (t+1) (r+6*(t+1:Nat)+j) = _
  rw [this, show r+6*(t+1:Nat)+j = r+6*t+(j+6) by omega]
  rfl

private theorem moves {o : Nat} (ph : (z-r)%28 = 14)
    (h : ∀ t : Nat, Row (fun j => x t (r+6*t+j)) (if t%2 = 0 then o else swap o))
    (ne : o ≠ 28) :
    ((swap o-o:Int) = 0 ∨ (swap o-o:Int) = 3 ∨ (swap o-o:Int) = -3) ∧ Moves x z (r+o) (swap o-o) := by
  have m : o = 0 ∨ o = 19 ∨ o = 22 := by
    rcases (h 0).2 with c | c
    · exact .inl c.1
    · have := c.1
      simp at this; omega
  refine ⟨by rcases m with rfl | rfl | rfl <;> simp [swap], fun t => ?_⟩
  obtain ⟨-, a, b⟩ := (h t).right
  have e : r+o+6*t+(if t%2 = 0 then 0 else (swap o-o:Int)) =
      r+6*t+((if t%2 = 0 then o else swap o:Nat):Int) := by split <;> omega
  rw [e]
  refine ⟨fun i hi => ?_, ?_⟩
  · have := a (i-(r+6*t)) (by omega)
    rwa [← tile_cut ph t, show r+6*t+(i-(r+6*t)) = i by omega] at this
  · rw [tile_cut ph]
    exact b (by rcases m with rfl | rfl | rfl <;> simp [swap] <;> split <;> omega)

/-- It is enough that the cells west of a line of six cells a tick are right. -/
private theorem of_west (h : IsR30Z x) (ph : (z-r)%28 = 14)
    (west : ∀ (t : Nat) i, i < r+6*t → x t i = tile z t i) : Copy x z := by
  by_cases all : ∀ i, x 0 i = tile z 0 i
  · refine .inl fun t => ?_
    induction t with
    | zero => exact all
    | succ t ih => intro i; rw [h, ih, ih, ih, ← tile_rule]
  · obtain ⟨d, hd⟩ := Classical.not_forall.1 all
    have go (n : Nat) : ∀ r : Int, (z-r)%28 = 14 → d < r+n →
        (∀ (t : Nat) i, i < r+6*t → x t i = tile z t i) → Copy x z := by
      induction n with
      | zero => exact fun r _ l west => absurd (west 0 d (by omega)) hd
      | succ n ih =>
        intro r ph l west
        obtain ⟨o, k⟩ := rows (u := fun t j => x t (r+6*t+j)) (next_row h r) fun t j hj => by
          rw [← tile_cut ph t]; exact west t _ (by omega)
        by_cases c : o = 28
        · subst c
          refine ih (r+28) (by omega) (by omega) fun t i hi => ?_
          have := (k t).right.2.1 (i-(r+6*t)) (by rw [show swap 28 = 28 from rfl, ite_self]; omega)
          rwa [← tile_cut ph t, show r+6*t+(i-(r+6*t)) = i by omega] at this
        · exact .inr ⟨_, _, moves ph k c⟩
    exact go (d-r+1).toNat r ph (by omega) west

/-! ### From a pair to the first row -/

private theorem west_of (h : IsR30Z x) (c : Int) : West fun t j => x t (c-j) := fun t j => by
  change x (t+1) (c-(j+1:Nat)) = xor (x t (c-(j+2:Nat))) (x t (c-(j+1:Nat)) || x t (c-j))
  rw [h, rule, show c-(j+1:Nat)-1 = c-(j+2:Nat) by omega, show c-(j+1:Nat)+1 = c-j by omega]

private theorem next (h : IsR30Z x) {i : Int} {u : Nat} (one : ∀ t, u ≤ t → x t (i-1) = tile z t (i-1))
    (two : ∀ t, u ≤ t → x t (i-2) = tile z t (i-2)) {t : Nat} (ht : u+wait (z-i+6*u) ≤ t) :
    x t i = tile z t i := by
  have := next_column (west_of h (i+2)) (z := z-i-2) (j := 0) (u := u) (t := t)
    (fun t ht => by
      rw [show i+2-((0+3:Nat):Int) = i-1 by omega, one t ht]; exact Q_congr (by omega))
    (fun t ht => by
      rw [show i+2-((0+4:Nat):Int) = i-2 by omega, two t ht]; exact Q_congr (by omega))
    (by rwa [show z-i-2+((0:Nat)+2)+6*(u:Int) = z-i+6*u by omega])
  rw [show i+2-((0+2:Nat):Int) = i by omega] at this
  exact this.trans (Q_congr (by omega))

/-- From a place with the letter 23 on, six more columns are right after every tick. -/
private theorem six (h : IsR30Z x) {u : Nat} (ph : (z-r+6*u)%28 = 23)
    (ok : ∀ t, u ≤ t → ∀ i, i < r → x t i = tile z t i) (n : Nat) :
    ∀ t, u+n ≤ t → ∀ i, i < r+6*n → x t i = tile z t i := by
  induction n with
  | zero => exact fun t ht i hi => ok t (by omega) i (by omega)
  | succ n ih =>
    have more (k : Nat) : k < 6 → ∀ t, u+(n+1) ≤ t → ∀ i, i ≤ r+6*n+k → x t i = tile z t i := by
      induction k with
      | zero =>
        intro _ t ht i hi
        by_cases c : i < r+6*n
        · exact ih t (by omega) i c
        · refine next h (u := u+n) (fun v hv => ih v hv _ (by omega))
            (fun v hv => ih v hv _ (by omega)) ?_
          rw [wait, ite_eq_left (by omega)]; omega
      | succ k jh =>
        intro hk t ht i hi
        by_cases c : i ≤ r+6*n+k
        · exact jh (by omega) t ht i c
        · refine next h (u := u+(n+1)) (fun v hv => jh (by omega) v hv _ (by omega))
            (fun v hv => jh (by omega) v hv _ (by omega)) ?_
          rw [wait, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    exact fun t ht i hi => more 5 (by omega) t ht i (by omega)

private theorem of_pair (h : IsR30Z x) {a : Int} {T : Nat} (o : ∀ t : Nat, x (T+t) (a-t) = true)
    {c : Int} {S p : Nat} (hp : 0 < p) (lt : p < 36) (e : Repeat x c S p) : ∃ z, Copy x z := by
  obtain ⟨C, hC, hC'⟩ : ∃ C : Int, a ≤ C ∧ c+2 ≤ C := ⟨max a (c+2), by omega, by omega⟩
  have o' (t : Nat) : x (T+t) (C-((C-a).toNat+t:Nat)) = true := by
    rw [show C-(((C-a).toNat+t:Nat):Int) = a-t by omega]; exact o t
  obtain ⟨-, z, all⟩ := pair_below_36 (west_of h C) o' hp lt (b := (C-c).toNat) (S := S) fun t ht => by
    rw [show C-((C-c).toNat:Int) = c by omega, show C-(((C-c).toNat+1:Nat):Int) = c-1 by omega]
    exact e t ht
  have ok (t : Nat) (ht : S ≤ t) (i : Int) (hi : i ≤ c) : x t i = tile (z+C) t i := by
    have := all t ht (C-i).toNat (by omega) (by omega)
    rw [show C-((C-i).toNat:Int) = i by omega] at this
    exact this.trans (Q_congr (by omega))
  obtain ⟨q, lq, ph⟩ : ∃ q, q ≤ c+1 ∧ (z+C-q+6*S)%28 = 23 :=
    ⟨c+1-(c+1-(z+C+6*S-23))%28, by omega, by omega⟩
  have up := six h ph fun t ht i hi => ok t ht i (by omega)
  have ph' : (z+C-(q-6*S-19))%28 = 14 := by omega
  have down (n : Nat) : ∀ t : Nat, S ≤ t+n → ∀ i, i < q-6*S-19+6*t → x t i = tile (z+C) t i := by
    induction n with
    | zero => exact fun t ht i hi => up (t-S) t (by omega) i (by omega)
    | succ n ih =>
      intro t ht i hi
      have := back_west (next_row h (q-6*S-19) t) (fun j hj => by
        rw [← tile_cut ph' (t+1)]; exact ih (t+1) (by omega) _ (by omega)) (i-(q-6*S-19+6*t)) (by omega)
      rwa [← tile_cut ph' t, show q-6*S-19+6*t+(i-(q-6*S-19+6*t)) = i by omega] at this
  exact ⟨z+C, of_west h ph' fun t => down S t (by omega)⟩

/-! ### When a pair starts to repeat -/

/-- In the tile, and in the tile up to a moving wrong cell, two neighbouring columns repeat from the
tick `S` on after some number of ticks just when the row at the tick `S` is right up to them. They then
repeat after 14 ticks. -/
theorem onset (h : IsR30Z x) (k : Copy x z) (c : Int) (S : Nat) :
    (∃ p, 0 < p ∧ Repeat x c S p) ↔ ∀ i, i ≤ c → x S i = tile z S i := by
  constructor
  · rintro ⟨p, hp, e⟩ i hi
    have per := pair_west (west_of h c) (b := 0) (S := S) (p := p) (fun t ht => by
      simpa using e t ht) (c-i).toNat
    simp only [Nat.zero_add, show c-((c-i).toNat:Int) = i by omega] at per
    rcases k with all | ⟨d, δ, v, m⟩
    · exact all S i
    · have l := Nat.le_mul_of_pos_right (i-d+4).toNat hp
      have q := periodic_mul (f := fun t => x t i) per (14*(i-d+4).toNat) S (Nat.le_refl _)
      rw [Nat.mul_assoc] at q
      rw [← q, (m _).1 i (by split <;> omega)]
      exact tile_congr (by omega)
  · intro e
    have all : ∀ t, S ≤ t → ∀ i, i ≤ c → x t i = tile z t i := by
      rcases k with all | ⟨d, δ, v, m⟩
      · exact fun t _ i _ => all t i
      · intro t ht i hi
        have l : c < d+6*S+(if S%2 = 0 then 0 else δ) := Int.lt_of_not_ge fun l => (m S).2 (e _ l)
        refine (m t).1 i ?_
        by_cases c : t = S
        · subst c; omega
        · split at l <;> split <;> omega
    refine ⟨14, by omega, fun t ht => ?_⟩
    rw [all t ht c (by omega), all t ht (c-1) (by omega), all (t+14) (by omega) c (by omega),
      all (t+14) (by omega) (c-1) (by omega)]
    exact ⟨tile_congr (by omega), tile_congr (by omega)⟩

/-- A history with a black diagonal that moves west one cell a tick, in which two neighbouring columns
repeat after fewer than 36 ticks, is the tile, or the tile up to a first wrong cell in every row that
moves six cells a tick, or three and nine cells in turn. All these histories have such a diagonal and
such a pair. -/
theorem short_iff (h : IsR30Z x) : ((∃ (a : Int) (T : Nat), ∀ t : Nat, x (T+t) (a-t) = true) ∧
    ∃ c S p, 0 < p ∧ p < 36 ∧ Repeat x c S p) ↔ ∃ z, Copy x z := by
  constructor
  · rintro ⟨⟨a, T, o⟩, c, S, p, hp, lt, e⟩
    exact of_pair h o hp lt e
  · rintro ⟨z, k⟩
    obtain ⟨b, west⟩ : ∃ b : Int, ∀ (t : Nat) i, i ≤ b → x t i = tile z t i := by
      rcases k with all | ⟨d, δ, v, m⟩
      · exact ⟨0, fun t i _ => all t i⟩
      · exact ⟨d-4, fun t i hi => (m t).1 i (by split <;> omega)⟩
    refine ⟨⟨z-(z-b).toNat, (z-b).toNat, fun t => ?_⟩, b, 0, 14, by omega, by omega, fun t _ => ?_⟩
    · have black : ∀ m : Nat, m < 4 → Q (7*m) = true := by decide +kernel
      rw [west _ _ (by omega), ← black (((z-b).toNat+t)%4) (by omega)]
      exact Q_congr (by omega)
    · rw [west _ _ (by omega), west _ _ (by omega), west _ _ (by omega), west _ _ (by omega)]
      exact ⟨tile_congr (by omega), tile_congr (by omega)⟩

/-- If the first row is periodic from some cell on to the east, then no cell is wrong. -/
theorem periodic_right (h : IsR30Z x) (k : Copy x z) {l : Int} {q : Nat} (hq : 0 < q)
    (e : ∀ i, l ≤ i → x 0 (i+q) = x 0 i) : ∀ t i, x t i = tile z t i := by
  have per (t : Nat) : ∀ i, l+t ≤ i → x t (i+q) = x t i := by
    induction t with
    | zero => exact fun i hi => e i (by omega)
    | succ t ih =>
      intro i hi
      rw [h, h, show i+q-1 = i-1+q by omega, show i+q+1 = i+1+q by omega, ih _ (by omega),
        ih _ (by omega), ih _ (by omega)]
  have many (t : Nat) (i : Int) (hi : l+t ≤ i) (n : Nat) : x t (i+(n*q:Nat)) = x t i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Int.natCast_add, ← Int.add_assoc, per t _ (by omega), ih]
  rcases k with all | ⟨d, δ, v, m⟩
  · exact all
  · obtain ⟨t, ht⟩ : ∃ t : Nat, l-d+(28*q:Nat)+3 ≤ t := ⟨(l-d+(28*q:Nat)+3).toNat, by omega⟩
    have w := m t
    obtain ⟨D, e⟩ : ∃ D, D = d+6*t+(if t%2 = 0 then 0 else δ) := ⟨_, rfl⟩
    have far : l+t ≤ D-(28*q:Nat) := by rw [e]; split <;> omega
    rw [← e] at w
    have a := many t (D-(28*q:Nat)) far 28
    rw [Int.sub_add_cancel, w.1 (D-(28*q:Nat)) (by omega)] at a
    exact absurd (a.trans (tile_congr (by omega))) w.2

/-! ### The motions exist -/

/-- Every row is, up to a column `j`, the next row of `Rule30CenterLayer.back`. -/
private theorem past (y : Int → Bool) (j : Nat) {i : Int} (hi : i ≤ j) :
    evol (fun p => Rule30CenterLayer.back y j ((j : Int)+1-p).toNat) 1 i = y i := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (j : Int)-n := ⟨((j : Int)-i).toNat, by omega⟩
  change xor (Rule30CenterLayer.back y j _)
    (Rule30CenterLayer.back y j _ || Rule30CenterLayer.back y j _) = _
  rw [show ((j : Int)+1-((j : Int)-n-1)).toNat = n+2 by omega,
    show ((j : Int)+1-((j : Int)-n)).toNat = n+1 by omega,
    show ((j : Int)+1-((j : Int)-n+1)).toNat = n by omega]
  exact Rule30Realization.xor_xor_cancel _ _

private theorem finite (n : Nat) : ∀ (o : Nat) (r : Int), (o = 0 ∨ o = 19 ∨ o = 22) →
    ∃ y, ∀ t : Nat, t ≤ n → Row (fun j => evol y t (r+6*t+j)) (if t%2 = 0 then o else swap o) := by
  induction n with
  | zero =>
    intro o r ho
    have key : ∀ o, (o = 19 ∨ o = 22) → ((stage 10).any fun w => wrongAt w o) = true := by
      rintro o (rfl | rfl) <;> decide +kernel
    obtain ⟨w, hw⟩ : ∃ w, o = 0 ∧ w = 0 ∨ o ∈ [19, 22, 28] ∧ w ∈ stage 10 ∧ wrongAt w o = true := by
      rcases ho with c | c
      · exact ⟨0, .inl ⟨c, rfl⟩⟩
      · obtain ⟨w, m, f⟩ := List.any_eq_true.1 (key o c)
        exact ⟨w, .inr ⟨by simp; omega, m, f⟩⟩
    refine ⟨fun i => if i < r then B (i-r) else w.testBit (i-r).toNat, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    have e (j : Nat) : w.testBit j =
        if r+6*(0:Nat)+(j:Int) < r then B (r+6*(0:Nat)+j-r) else w.testBit (r+6*(0:Nat)+j-r).toNat := by
      rw [ite_eq_right (by omega)]; congr 1; omega
    refine ⟨fun j hj => ?_, ?_⟩
    · change (if r+6*(0:Nat)+j < r then B (r+6*(0:Nat)+j-r) else _) = _
      rw [ite_eq_left (by omega)]; congr 1; omega
    · rcases hw with ⟨c, rfl⟩ | ⟨m, hw, f⟩
      · exact .inl ⟨c, (e 0).symm.trans (Nat.zero_testBit 0)⟩
      · exact .inr ⟨m, w, hw, f, fun j _ => e j⟩
  | succ n ih =>
    intro o r ho
    obtain ⟨y, hy⟩ := ih (swap o) (r+6) (by rcases ho with rfl | rfl | rfl <;> simp [swap])
    obtain ⟨k, hk⟩ : ∃ k : Nat, r+7*n+50 ≤ k := ⟨(r+7*n+50).toNat, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, ∀ i, i ≤ (k : Int) → evol v 1 i = y i := ⟨_, fun i => past y k⟩
    have later (t : Nat) (i : Int) (h : i+t ≤ k) : evol v (t+1) i = evol y t i := by
      rw [← Rule30CenterLayer.evol_after]
      exact Rule30EtherEdgeZero.agree_cone (fun _ _ => rfl) (fun _ _ => rfl) k hv t i h
    refine ⟨v, fun t ht => ?_⟩
    have shift (t : Nat) (ht : t ≤ n) :
        Row (fun j => evol v (t+1) (r+6*(t+1:Nat)+j)) (if (t+1)%2 = 0 then o else swap o) := by
      have := (hy t ht).congr (w := fun j => evol v (t+1) (r+6*(t+1:Nat)+j)) fun j _ => by
        rw [later _ _ (by omega)]; congr 1; omega
      rwa [← apply_ite swap, ← turns] at this
    cases t with
    | zero =>
      have := (shift 0 (by omega)).back (next_row (x := evol v) (fun _ _ => rfl) r 0)
      rwa [turns, swap_swap] at this
    | succ t => exact shift t (by omega)

/-- Each of the three motions occurs in a history of the whole line. -/
theorem motions_exist (v : δ = 0 ∨ δ = 3 ∨ δ = -3) : ∃ x z d, IsR30Z x ∧ Moves x z d δ := by
  obtain ⟨o, ho, rfl⟩ : ∃ o : Nat, (o = 0 ∨ o = 19 ∨ o = 22) ∧ δ = swap o-o := by
    rcases v with rfl | rfl | rfl
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨19, by simp, rfl⟩
    · exact ⟨22, by simp, rfl⟩
  have spec := fun n => (finite n o 0 ho).choose_spec
  obtain ⟨u, hu⟩ := Rule30BinaryLimits.limit_prefix fun n j => (finite n o 0 ho).choose j
  refine ⟨evol fun i => if i < 0 then B i else u i.toNat, 14, 0+o, fun _ _ => rfl,
    (moves (by decide) (fun t => ?_) (by omega)).2⟩
  obtain ⟨n, hn, e⟩ := hu (7*t+38) t
  refine (spec n t hn).congr fun j hj => (Rule30EtherEdgeZero.agree_cone (fun _ _ => rfl)
    (fun _ _ => rfl) (7*t+37) (fun i hi => ?_) t _ (by omega)).symm
  change (if i < 0 then B i else u i.toNat) = (finite n o 0 ho).choose i
  by_cases c : i < 0
  · rw [ite_eq_left c]
    have r : (finite n o 0 ho).choose (0+6*(0:Nat)+i) = B i := (spec n 0 (by omega)).1 i c
    rw [show (0+6*(0:Nat)+i : Int) = i by omega] at r
    exact r.symm
  · rw [ite_eq_right c, ← e i.toNat (by omega), show (i.toNat:Int) = i by omega]

end Rule30ShortPairs

end Rule30Submission

module
public import Ruliology.CellularAutomata.Rule30Quiet
public import Ruliology.CellularAutomata.Rule30GateTrapBranching

/-!
# Condrey's pattern beside 0111

The family has period 28 and 29 members. They are the 28 rotations of David L. Condrey's pattern
1001001000000000101000000000 and the white sequence. Two members agreeing on 14 consecutive samples
are equal (`patterns`). Members share 13 or at most 9 samples, so ruling out two words of 46 and 47
bits raises the shortest break from w − 14 to w − 10 failed starts for every width w ≥ 32 (`ten`).

Drive the cells east of a column that reads 0111 repeatedly, and read the first of them before each
block of four ticks (`reading`). At width 31 one such row has a break of 17 = 31 − 14 failed starts
(`width31`). Another has breaks of exactly w − 10 at every width w from 28 to 149, and reads white
for ever after (`widths28to149`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30QuietExample
set_option autoImplicit false
open Rule30Quiet
open Rule30GateTrapBranching (rightStep rightStep_bit)

/-- Black at 0, 3, 6, 16 and 18 modulo 28. -/
def motif (i : Nat) : Bool := [0,3,6,16,18].contains (i % 28)

/-- The 28 rotations, and white at p = 28. -/
def phase (p i : Nat) : Bool := p < 28 && motif (p+i)

/-- The 29 patterns. -/
def Family (f : Nat → Bool) : Prop := ∃ p, p < 29 ∧ f = phase p

private theorem again (p i : Nat) : phase p (i+28) = phase p i := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

/-- The rotation seen from a later sample. -/
private theorem from_here (p a : Nat) :
    ∃ q, q < 29 ∧ ∀ i, phase p (a+i) = phase q i := by
  by_cases e : p < 28
  · refine ⟨(p+a) % 28,by omega,fun i => ?_⟩
    simp only [phase, motif, e, show (p+a) % 28 < 28 by omega, Nat.mod_add_mod, Nat.add_assoc]
  · exact ⟨28,by decide,fun i => by simp [phase, e]⟩

private theorem apart : ∀ p q : Fin 29, (∀ i : Fin 14, phase p i = phase q i) →
    ∀ i : Fin 28, phase p i = phase q i := by decide +kernel

private theorem everywhere {p q : Nat} (h : ∀ i : Fin 28, phase p i = phase q i) (i : Nat) :
    phase p i = phase q i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i < 28
    · exact h ⟨i,l⟩
    · have e := ih (i-28) (by omega)
      rwa [← again p, ← again q, show i-28+28 = i by omega] at e

theorem patterns : Templates Family 28 14 where
  le := by decide
  periodic := by rintro _ ⟨p,_,rfl⟩ t; exact again p t
  determined := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ a eq
    obtain ⟨u,hu,eu⟩ := from_here p a
    obtain ⟨v,hv,ev⟩ := from_here q a
    have all := everywhere (apart ⟨u,hu⟩ ⟨v,hv⟩ fun i => by
      rw [← eu, ← ev]; exact eq i i.isLt)
    funext i
    have back (p : Nat) (m : Nat) : phase p (i+28*m) = phase p i := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, again, ih]
    have e := all (i+28*a-a)
    rwa [← eu, ← ev, show a+(i+28*a-a) = i+28*a by omega, back, back] at e

/-- One of the two words to exclude, 46 samples, the first at the right end. Each word ends one pattern
and begins another on 13 shared samples. -/
def wordA : Nat := 0b1000000000100100100000000010010010000000001010
/-- The other, 47 samples, the first at the right end. -/
def wordB : Nat := 0b01001000000000101000000000101000000000100100100

/-- The first l bits of the word occur in b as consecutive samples. -/
def Contains (b : Nat → Bool) (word l : Nat) : Prop := ∃ s, ∀ i < l, b (s+i) = word.testBit i

private theorem joins : ∀ p q : Fin 29, (∀ i : Fin 10, phase p (22+i) = phase q (22+i)) →
    phase p 32 ≠ phase q 32 →
    (∀ i : Fin 46, (if 1+i.val < 32 then phase p (1+i) else phase q (1+i)) = wordA.testBit i) ∨
    (∀ i : Fin 47, (if i.val < 32 then phase p i else phase q i) = wordB.testBit i) := by
  decide +kernel

/-- If b contains neither word, every disagreement at lag 28 gives w − 10 consecutive failed starts,
at every width w ≥ 32. -/
theorem ten {b : Nat → Bool} (noA : ¬ Contains b wordA 46) (noB : ¬ Contains b wordB 47) {w k : Nat}
    (wide : 32 ≤ w) (hk : w ≤ k+11) (bad : b k ≠ b (k+28)) :
    ∃ s, k+11 ≤ s+w ∧ s+w ≤ k+29 ∧ ∀ i, s ≤ i → i < s+(w-10) → ¬ Matches Family w b i := by
  refine failed_windows_of_excluded (e:=10) (l:=32) (r:=28) patterns.periodic (by decide) (by omega)
    wide (by omega) (by omega) bad ?_
  intro f g hf hg a c long deep same ne left right
  have near : c < a+14 := Nat.lt_of_not_le fun far => ne (congrFun
    (patterns.determined f g hf hg a fun i hi => same _ (by omega) (by omega)) c)
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  obtain ⟨u,hu,eu⟩ := from_here p (c-32)
  obtain ⟨v,hv,ev⟩ := from_here q (c-32)
  have read (i : Nat) (hi : i < 47) : b (c-32+i) = if i < 32 then phase u i else phase v i := by
    split
    · rw [← eu]; exact left _ (by omega) (by omega)
    · rw [← ev]; exact right _ (by omega) (by omega)
  rcases joins ⟨u,hu⟩ ⟨v,hv⟩ (fun i => by rw [← eu, ← ev]; exact same _ (by omega) (by omega))
    (by rwa [← eu, ← ev, Nat.sub_add_cancel deep]) with h | h
  · exact noA ⟨c-32+1,fun i hi => by rw [Nat.add_assoc, read _ (by omega)]; exact h ⟨i,hi⟩⟩
  · exact noB ⟨c-32,fun i hi => (read i hi).trans (h ⟨i,hi⟩)⟩

/-! ## Rows east of a column that reads 0111 repeatedly -/

/-- The row, bit i at i + 1 cells east of the driven column, after k blocks of four ticks. -/
def after (row : Nat) : Nat → Nat
  | 0 => row
  | k+1 => rightStep true (rightStep true (rightStep true (rightStep false (after row k))))

/-- The cell next to the driven column before block k. -/
def reading (row k : Nat) : Bool := (after row k).testBit 0

private theorem matches_iff {w : Nat} {b : Nat → Bool} {s : Nat} :
    Matches Family w b s ↔ ∃ p : Fin 29, ∀ i : Fin w, b (s+i) = phase p (s+i) := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
    exact ⟨⟨p,hp⟩,fun i => h _ (by omega) (by omega)⟩
  · rintro ⟨p,h⟩
    refine ⟨_,⟨p,p.isLt,rfl⟩,fun i i1 i2 => ?_⟩
    have := h ⟨i-s,by omega⟩
    rwa [show s+(i-s) = i by omega] at this

private theorem record31 : ∀ k : Fin 49,
    reading 3831238852164722145895867567868019119164153429088206808 k =
      Nat.testBit 160531382665362 k := by decide +kernel

private theorem check31 : ∀ i : Fin 19, (∃ p : Fin 29, ∀ j : Fin 31,
    Nat.testBit 160531382665362 (i+j) = phase p (i+j)) ↔ i.val = 0 ∨ i.val = 18 := by
  decide +kernel

/-- At width 31 this row matches at 0 and at 18, and the 17 = 31 − 14 starts between them fail. -/
theorem width31 (i : Nat) (hi : i ≤ 18) :
    Matches Family 31 (reading 3831238852164722145895867567868019119164153429088206808) i ↔ i = 0 ∨ i = 18 := by
  rw [matches_iff, ← check31 ⟨i,by omega⟩]
  constructor <;> rintro ⟨p,h⟩ <;> refine ⟨p,fun j => ?_⟩
  · exact (record31 ⟨i+j,by omega⟩).symm.trans (h j)
  · exact (record31 ⟨i+j,by omega⟩).trans (h j)

/-! A row whose first 13 cells lie in this set of 27 stays in it, whatever comes further east, and
reads white for ever. -/

private def trap : List Nat :=
  [106, 164, 618, 676, 1188, 1642, 1700, 2212, 2666, 2724, 3690, 3748, 4138, 4202, 4260, 4714, 4772,
   5284, 5738, 5796, 6052, 6308, 6762, 6820, 7786, 7844, 8100]

private theorem near (c : Bool) {x y k : Nat} (h : x % 2^(k+1) = y % 2^(k+1)) :
    rightStep c x % 2^k = rightStep c y % 2^k := by
  have bit (j : Nat) (hj : j < k+1) : x.testBit j = y.testBit j := by
    have e := congrArg (fun z => z.testBit j) h
    simpa [Nat.testBit_mod_two_pow, hj] using e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · rw [rightStep_bit, rightStep_bit, bit i (by omega), bit (i+1) (by omega), bit (i-1) (by omega)]
  · simp [hi]

private theorem closed : ∀ u ∈ trap, u % 2 = 0 ∧ ∀ e : Fin 16, after (u+8192*e) 1 % 8192 ∈ trap := by
  decide +kernel

private theorem stays {x : Nat} (h : x % 8192 ∈ trap) : after x 1 % 8192 ∈ trap := by
  have e := (closed _ h).2 ⟨x % 131072 / 8192,by omega⟩
  rw [show x % 8192+8192*(x % 131072 / 8192) = x % 131072 by omega] at e
  have same : x % 2^17 = x % 131072 % 2^17 := (Nat.mod_mod _ _).symm
  exact (near true (near true (near true (near false same))) : after x 1 % 2^13 = _) ▸ e

private theorem white {x : Nat} (h : x % 8192 ∈ trap) (k : Nat) : (after x k).testBit 0 = false := by
  have all : after x k % 8192 ∈ trap := by
    induction k with
    | zero => exact h
    | succ k ih => exact stays ih
  have := (closed _ all).1
  rw [Nat.testBit_zero, show after x k % 2 = 0 by omega]
  rfl

private theorem after_add (x a b : Nat) : after x (a+b) = after (after x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, after, after, ih]

private theorem record149 : (∀ i : Fin 149, reading 12002928 (15+i) = phase 20 (15+i)) ∧
    after 12002928 155 % 8192 ∈ trap := by decide +kernel

private theorem white_from (k : Nat) (hk : 155 ≤ k) : reading 12002928 k = false := by
  have := white record149.2 (k-155)
  rwa [← after_add, Nat.add_sub_of_le hk] at this

private theorem no_ten : phase 20 154 = true ∧ ∀ p : Fin 28, ∃ j : Fin 10, phase p (155+j) = true := by
  decide +kernel

/-- For every width w from 28 to 149, the starts of this row from 164 − w on that fail are the w − 10
starts after 164 − w and before 155. -/
theorem widths28to149 {w : Nat} (h28 : 28 ≤ w) (h149 : w ≤ 149) {i : Nat} (hi : 164 ≤ i+w) :
    Matches Family w (reading 12002928) i ↔ i+w = 164 ∨ 155 ≤ i := by
  have early (q : Nat) (q1 : 15 ≤ q) (q2 : q < 164) : reading 12002928 q = phase 20 q := by
    have := record149.1 ⟨q-15,by omega⟩
    rwa [show 15+(q-15) = q by omega] at this
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hit⟩
    apply Classical.byContradiction
    intro no
    have black := (hit 154 (by omega) (by omega)).symm.trans
      ((early 154 (by decide) (by decide)).trans no_ten.1)
    by_cases e : p < 28
    · obtain ⟨j,hj⟩ := no_ten.2 ⟨p,e⟩
      have := (hit (155+j) (by omega) (by omega)).symm.trans (white_from _ (by omega))
      exact Bool.noConfusion (hj.symm.trans this)
    · simp [phase, e] at black
  · rintro (h | h)
    · exact ⟨_,⟨20,by decide,rfl⟩,fun q q1 q2 => early q (by omega) (by omega)⟩
    · exact ⟨_,⟨28,by decide,rfl⟩,fun q q1 _ => by rw [white_from q (by omega)]; rfl⟩

end Ruliology.CellularAutomata.Rule30QuietExample

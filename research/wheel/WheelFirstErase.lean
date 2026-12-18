module

public import WheelForced

/-!
The first XY/YX switch disappears at depth 757, independently of everything later.
Compare a six-choice context with packed columns, following the erasure method in
Nersissian and Claude's Rule30PeriodTwoSwapBlocks.
-/
@[expose] public section
namespace WheelPair128
open Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks
  (columns pack pack_bit pack_lt col_local col_late initial initial_from_longer)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def seg (x : Bool) : Nat :=
  if x then 339949735081569325423961865565673291710 else 339949735086216134043105596455950155710

private theorem seg_ok : ∀ x : Bool, ∀ i : Fin 128,
    (seg x).testBit i.val = ((block x)[i.val]?).getD false := by decide +kernel

private theorem seg_lt : ∀ x : Bool, seg x < 2^128 := by decide +kernel

private def add (x : Bool) (tail : Nat) := seg x ||| (tail <<< 128)

private theorem low (x : Bool) (tail i : Nat) (hi : i < 128) :
    (add x tail).testBit i = ((block x)[i]?).getD false := by
  unfold add
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [show ¬128 ≤ i by omega]
  exact seg_ok x ⟨i,hi⟩

private theorem high (x : Bool) (tail i : Nat) :
    (add x tail).testBit (i+128) = tail.testBit i := by
  unfold add
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (seg_lt x)
    (Nat.pow_le_pow_right (by decide) (by omega))), Nat.testBit_shiftLeft]
  simp

private def packed (b c d e f g h : Bool) :=
  add b (add c (add d (add e (add f (add g (add h 0))))))

private def test (b c d e f g h : Bool) :=
  columns (packed b c d e f g h) 757

private theorem cases64 : ∀ c d e f g h : Bool,
    test false c d e f g h = test true c d e f g h := by
  decide +kernel

private def mask (a : Nat → Bool) :=
  packed (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)

private theorem small_eq {a b : Nat → Bool} (h : ∀ i ≥ 1, a i = b i) :
    columns (mask a) 757 = columns (mask b) 757 := by
  change test (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) =
         test (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide)]
  cases a 0 <;> cases b 0
  · rfl
  · exact cases64 _ _ _ _ _ _
  · exact (cases64 _ _ _ _ _ _).symm
  · rfl

private theorem locality (a : Nat → Bool) (t : Nat) (ht : t < 850) :
    (mask a).testBit t = tape a t := by
  unfold mask packed tape
  generalize e : t%128 = i
  match q : t/128 with
  | 0 =>
    rw [show t = i by omega, low _ _ _ (by omega)]
  | 1 =>
    rw [show t = i+128 by omega, high, low _ _ _ (by omega)]
  | 2 =>
    rw [show t = i+128+128 by omega, high, high, low _ _ _ (by omega)]
  | 3 =>
    rw [show t = i+128+128+128 by omega, high, high, high, low _ _ _ (by omega)]
  | 4 =>
    rw [show t = i+128+128+128+128 by omega, high, high, high, high, low _ _ _ (by omega)]
  | 5 =>
    rw [show t = i+128+128+128+128+128 by omega, high, high, high, high, high, low _ _ _ (by omega)]
  | 6 =>
    rw [show t = i+128+128+128+128+128+128 by omega, high, high, high, high, high, high, low _ _ _ (by omega)]
  | _ + 7 => omega

private theorem tail_eq {a b : Nat → Bool} (h : ∀ i ≥ 1, a i = b i)
    {t : Nat} (ht : t ≥ 93) : tape a t = tape b t := by
  unfold tape
  by_cases hi : t / 128 ≥ 1
  · rw [h _ hi]
  · have e : ∀ x y : Bool, ∀ i : Fin 35,
        ((block x)[i.val + 93]?).getD false = ((block y)[i.val + 93]?).getD false := by
      decide +kernel
    have g := e (a (t/128)) (b (t/128)) ⟨t%128-93,by omega⟩
    rwa [show t%128-93+93=t%128 by omega] at g

/-- All choices after the first can be arbitrary. -/
theorem first_erased {a b : Nat → Bool} (h : ∀ i ≥ 1, a i = b i)
    (j : Nat) (hj : 757 ≤ j) : initial (tape a) j = initial (tape b) j := by
  let N := 850 + j
  let m (c : Nat → Bool) := pack (tape c) N
  have early (c : Nat → Bool) (t : Nat) (ht : t < 850) :
      (m c).testBit t = (mask c).testBit t :=
    (pack_bit N _ _ (by unfold N; omega)).trans (locality c t ht).symm
  have late (t : Nat) (ht : t ≥ 93) : (m a).testBit t = (m b).testBit t := by
    unfold m
    by_cases hn : t < N
    · rw [pack_bit _ _ _ hn, pack_bit _ _ _ hn, tail_eq h ht]
    · have eq (c : Nat → Bool) : (m c).testBit t = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      exact (eq a).trans (eq b).symm
  have same (t : Nat) :
      (columns (m a) 757).2.testBit t = (columns (m b) 757).2.testBit t ∧
      (columns (m a) 757).1.testBit t = (columns (m b) 757).1.testBit t := by
    by_cases ht : t ≥ 93
    · exact col_late late 757 t ht
    · have A := col_local (early a) 757 t (by omega)
      have B := col_local (early b) 757 t (by omega)
      rw [small_eq h] at A
      exact ⟨A.1.trans B.1.symm,A.2.trans B.2.symm⟩
  have grow (d : Nat) : columns (m a) (757+d) = columns (m b) (757+d) := by
    induction d with
    | zero =>
      exact Prod.ext (Nat.eq_of_testBit_eq fun t => (same t).2)
        (Nat.eq_of_testBit_eq fun t => (same t).1)
    | succ d ih =>
      rw [show 757+(d+1) = 757+d+1 by omega, columns, columns, ih]
  have eq := grow (j-757)
  rw [show 757+(j-757)=j by omega] at eq
  rw [initial_from_longer _ (N:=N) (by unfold N; omega),
    initial_from_longer _ (N:=N) (by unfold N; omega)]
  exact congrArg (fun p : Nat × Nat => p.2.testBit 0) eq

end WheelPair128

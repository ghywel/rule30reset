import Ruliology.CellularAutomata.Rule30PredecessorCounts
import Ruliology.CellularAutomata.Rule30Predecessors
import Ruliology.CellularAutomata.Rule30SpatialPeriodLifting

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### New, for the kit module Rule30PredecessorCounts -/

namespace Rule30
open Ruliology.CellularAutomata.Rule30

/-- The sum of the `N`-th powers of the three roots of `x ^ 3 = x ^ 2 + 2`. -/
def powerSum : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | N + 3 => powerSum (N + 2) + 2 * powerSum N

/-- The sum of `f` over the transfer maps of all registers of length `N`. -/
private def total (f : Fn → Nat) (N : Nat) : Nat := ((regs N).map fun y => f (fn y)).sum

private def force (b : Bool) (k : Bool → Nat) : Nat := cond b (k true) (k false)

/-- `f g`, where the cells of `g` are evaluated first. So the kernel meets the same terms again. -/
private def value (f : Fn → Nat) (g : Fn) : Nat :=
  force g.1.1 fun a => force g.1.2 fun a' => force g.2.1.1 fun b => force g.2.1.2 fun b' =>
    force g.2.2.1.1 fun c => force g.2.2.1.2 fun c' => force g.2.2.2.1 fun d =>
      force g.2.2.2.2 fun d' => f ((a, a'), (b, b'), (c, c'), (d, d'))

private theorem value_eq (f : Fn → Nat) (g : Fn) : value f g = f g := by
  have force_eq (b : Bool) (k : Bool → Nat) : force b k = k b := by cases b <;> rfl
  simp only [value, force_eq]

/-- The sum of `f` over the two words that have one more cell in front than a word with map `g`. -/
private def next (f : Fn → Nat) (g : Fn) : Nat :=
  value f ((fn [false]).comp g) + value f ((fn [true]).comp g)

private theorem total_succ (f : Fn → Nat) (N : Nat) : total f (N + 1) = total (next f) N := by
  simp only [total, regs, List.map_append, List.sum_append, List.map_map, next, sum_map_add,
    value_eq]
  congr 2 <;> exact List.map_congr_left fun y _ => congrArg f (fn_append [_] y)

private theorem total_lin (a b c : Nat) (f g h : Fn → Nat) (N : Nat) :
    total (fun m => a * f m + b * g m + c * h m) N =
      a * total f N + b * total g N + c * total h N := by
  simp only [total]
  induction regs N with
  | nil => simp
  | cons y Y ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]; omega

/-- The number of ordered pairs of different predecessors, from the transfer map. -/
private def pairs (g : Fn) : Nat := g.fix * (g.fix - 1)

private theorem pairs_step (N : Nat) :
    1 * total pairs (N + 6) + 1 * total pairs (N + 4) + 2 * total pairs (N + 2) =
      2 * total pairs (N + 5) + 2 * total pairs (N + 3) + 0 * total pairs N := by
  have h : ∀ g ∈ allFn, 1 * next (next (next (next (next (next pairs))))) g +
      1 * next (next (next (next pairs))) g + 2 * next (next pairs) g =
      2 * next (next (next (next (next pairs)))) g + 2 * next (next (next pairs)) g +
      0 * pairs g := by decide +kernel
  simp only [total_succ, ← total_lin]
  exact congrArg List.sum (List.map_congr_left fun y _ => h _ (mem_allFn _))

private theorem total_pairs : ∀ N, 1 ≤ N → total pairs N = powerSum N + 1
  | 0, h => by omega
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => by decide +kernel
  | N + 7, _ => by
    have r := pairs_step (N + 1)
    have a := total_pairs (N + 3) (by omega)
    have b := total_pairs (N + 4) (by omega)
    have c := total_pairs (N + 5) (by omega)
    have d := total_pairs (N + 6) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    simp only [powerSum] at a b c d ⊢
    omega

/-- The number of registers without a predecessor, exactly: `c₀ = (powerSum N + 1) / 2 - [3 ∣ N]`.
Together with the relations above this gives all four counts. -/
theorem numWithPreds_zero_eq_powerSum (N : Nat) (hN : 1 ≤ N) :
    2 * numWithPreds 0 N + 2 * (if N % 3 = 0 then 1 else 0) = powerSum N + 1 := by
  have count (Y : List (List Bool)) (h : ∀ y ∈ Y, predCount y ≤ 3) :
      (Y.map fun y => predCount y * (predCount y - 1)).sum =
        2 * Y.countP (fun y => predCount y == 2) + 6 * Y.countP fun y => predCount y == 3 := by
    induction Y with
    | nil => rfl
    | cons y Y ih =>
      have hy := h y (by simp)
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih fun z hz => h z (by simp [hz]),
        beq_iff_eq]
      rcases (show predCount y = 0 ∨ predCount y = 1 ∨ predCount y = 2 ∨ predCount y = 3 by omega)
        with e | e | e | e <;> simp [e] <;> omega
  have a := numWithPreds_zero N hN
  have b := numWithPreds_three N hN
  have c := total_pairs N hN
  simp only [total, pairs, ← predCount_eq] at c
  rw [count _ fun y hy => predCount_le_three y (ne_nil_of_mem_regs hN hy)] at c
  simp only [numWithPreds] at a b ⊢
  omega

end Rule30

/-!
# Rule 30 on a ring goes on losing states at the rate of the first tick

A ring is a closed row of `N` cells. Let `lost t N` be the number of rings of `N` cells that no
ring of `N` cells turns into in `t` ticks.

* `lost_one`: the first tick loses `(powerSum N + 1) / 2` rings, one less if `3 ∣ N`. Here
  `powerSum N` is the sum of the `N`-th powers of the roots of `x ^ 3 = x ^ 2 + 2`. Wolfram,
  *Random Sequence Generation by Cellular Automata* (1986, p. 151), has the growth rate.
* `every_tick`: no later tick loses more, and each of the ticks `1, …, T + 1` loses at least the
  share `1 - (1 - 2 ^ -L) ^ (N / L)` of this number, where `L = 2 * T + 9`.
* `total_loss`: so `t` ticks lose `t * lost 1 N` rings, up to the share
  `(1 - 2 ^ -L) ^ (N / L)`, where `L = 2 * t + 7`.

Proof. A ring that is lost in tick `t + 1` was still reached after `t` ticks, and only from
rings without a predecessor. So there are at most `lost 1 N` of them. Conversely, let a ring
without a predecessor contain `word T`. Then each of its next `T + 1` successors has exactly one
predecessor, because it contains a run of one or four black cells between two white ones. So these
rings turn into different rings, and each of those is lost in the next tick. Few rings without a
predecessor avoid the word: cut the ring into slots of `2 * T + 11` cells. Any slot can be
overwritten so that it contains the word and the ring still has no predecessor (`overwrite`), and
at most `2 ^ (2 * T + 11)` rings become the same one. In `every_tick` this is done with
`word (T - 1)`, so there `L = 2 * T + 9`.
-/

namespace Rule30RingLoss
set_option autoImplicit false

open Rule30
open Rule30SpatialPeriodLifting (oneCodes zeroCodes eval encode wordCode runWord word_class
  eval_word step_encode)

/-- Some ring of `N` cells turns into `y` in `t` ticks. -/
def reached (t N : Nat) (y : List Bool) : Bool := (regs N).any fun x => Nat.repeat step t x == y

/-- The number of rings of `N` cells that no ring of `N` cells turns into in `t` ticks. -/
def lost (t N : Nat) : Nat := (regs N).countP fun y => !reached t N y

/-! ### Which rings a tick loses -/

private theorem repeat_mem {N : Nat} {x : List Bool} (h : x ∈ regs N) :
    ∀ t, Nat.repeat step t x ∈ regs N
  | 0 => h
  | t + 1 => mem_regs.2 ((length_step _).trans (mem_regs.1 (repeat_mem h t)))

private theorem repeat_step (x : List Bool) :
    ∀ t, Nat.repeat step t (step x) = Nat.repeat step (t + 1) x
  | 0 => rfl
  | t + 1 => congrArg step (repeat_step x t)

private theorem reached_iff {t N : Nat} {y : List Bool} :
    reached t N y = true ↔ ∃ x ∈ regs N, Nat.repeat step t x = y := by
  simp [reached]

private theorem reached_succ {t N : Nat} {y : List Bool} (h : reached (t + 1) N y = true) :
    reached t N y = true := by
  obtain ⟨x, hx, rfl⟩ := reached_iff.1 h
  exact reached_iff.2 ⟨step x, repeat_mem hx 1, repeat_step x t⟩

private theorem reached_one {N : Nat} {w : List Bool} (hN : 1 ≤ N) (hw : w ∈ regs N) :
    reached 1 N w = false ↔ predCount w = 0 := by
  obtain ⟨L, -, len, mem⟩ := hasPreds w (ne_nil_of_mem_regs hN hw)
  rw [← len, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, ← Bool.not_eq_true,
    reached_iff]
  simp only [mem, mem_regs, mem_regs.1 hw, Nat.repeat]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩

/-- The rings that are lost in tick `t + 1`. -/
private theorem lost_succ (t N : Nat) : lost (t + 1) N =
    lost t N + (regs N).countP fun y => reached t N y && !reached (t + 1) N y := by
  rw [lost, List.countP_eq_countP_filter_add _ _ (reached t N), List.countP_filter,
    List.countP_filter, Nat.add_comm, lost]
  congr 1 <;> refine List.countP_congr fun y _ => ?_
  · have := @reached_succ t N y
    cases h : reached t N y <;> cases h' : reached (t + 1) N y <;> simp_all
  · rw [Bool.and_comm]

/-- A ring that is lost in tick `t + 1` comes from a ring without a predecessor. -/
private theorem lost_succ_le (t N : Nat) : lost (t + 1) N ≤ lost t N + lost 1 N := by
  rw [lost_succ]
  refine Nat.add_le_add_left ?_ _
  rw [lost, List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (as := List.filter (fun y => !reached 1 N y) _) (f := Nat.repeat step t)]
  refine ((nodup_regs N).sublist List.filter_sublist).length_le_of_subset fun y hy => ?_
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hy
  obtain ⟨w, hw, rfl⟩ := reached_iff.1 hy.2.1
  refine List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro h
  obtain ⟨v, hv, rfl⟩ := reached_iff.1 h
  exact Bool.false_ne_true (hy.2.2.symm.trans (reached_iff.2 ⟨v, hv, (repeat_step v t).symm⟩))

/-! ### The transfer maps of a ring -/

/-- The transfer maps of all words: the 41 transformations of `Rule30SpatialPeriodLifting`, where
a pair of cells is coded as a number. -/
private def maps : List Fn := (oneCodes ++ zeroCodes).map fun c => Fn.ofFun fun s =>
  ((eval c (encode s.2 s.1)).val % 2 == 1, 2 ≤ (eval c (encode s.2 s.1)).val)

private theorem runWord_encode (s : State) :
    ∀ y, runWord y (encode s.2 s.1) = encode (F y s).2 (F y s).1
  | [] => rfl
  | b :: y => by rw [runWord, runWord_encode s y, step_encode]; rfl

private theorem fn_mem_maps (y : List Bool) : fn y ∈ maps := by
  refine List.mem_map.2 ⟨wordCode y, List.mem_append.2 ((word_class y).imp And.left And.left),
    congrArg Fn.ofFun (funext fun s => ?_)⟩
  rw [eval_word, runWord_encode]
  rcases F y s with ⟨_ | _, _ | _⟩ <;> rfl

/-- The number of predecessors of a ring, from the map of one of its words and that of the rest. -/
private theorem predCount_mid (A v B : List Bool) :
    predCount (A ++ (v ++ B)) = ((fn v).comp (fn (B ++ A))).fix := by
  rw [← predCount_rotate _ A.length, rotate_append, List.append_assoc, predCount_eq, fn_append]

/-! ### A word that leaves one predecessor after each of the next `T + 1` ticks -/

/-- `2 * T` white cells, three black ones, five white ones. -/
private def word (T : Nat) : List Bool :=
  List.replicate (2 * T) false ++ [true, true, true, false, false, false, false, false]

private theorem lin_prefix : ∀ m B : List Bool, lin m <+: lin (m ++ B)
  | _ :: b :: c :: m, B => (List.prefix_cons_inj _).2 (lin_prefix (b :: c :: m) B)
  | [], _ | [_], _ | [_, _], _ => List.nil_prefix

private theorem lin_infix {m : List Bool} : ∀ {x : List Bool}, m <:+: x → lin m <:+: lin x
  | [], h => by rw [List.infix_nil.1 h]; exact List.nil_infix
  | a :: x, h => by
    rcases List.infix_cons_iff.1 h with ⟨B, e⟩ | h
    · exact e ▸ (lin_prefix m B).isInfix
    · refine (lin_infix h).trans ?_
      match x with
      | [] | [_] => exact List.nil_infix
      | b :: c :: x => exact (List.suffix_cons _ _).isInfix

private theorem lin_zeros (v : List Bool) : ∀ n,
    lin (List.replicate (n + 2) false ++ v) = List.replicate n false ++ lin (false :: false :: v)
  | 0 => rfl
  | n + 1 => by
    show false :: lin (List.replicate (n + 2) false ++ v) = false :: (List.replicate n false ++ _)
    rw [lin_zeros v n]

private theorem step_infix {m x : List Bool} (h : m <:+: x) : lin m <:+: step x :=
  lin_infix (h.trans ⟨[x.getLastD false], [x.headD false], by simp [ext]⟩)

/-- Two words with a run of one or four black cells between two white ones. -/
private def runs : List (List Bool) :=
  [[false, false, true, false, false, false], [false, true, true, true, true, false]]

private theorem one_pred {v x : List Bool} (hv : v ∈ runs) (h : v <:+: x) : predCount x = 1 := by
  have check : ∀ v ∈ runs, ∀ g ∈ maps, ((fn v).comp g).fix = 1 := by decide +kernel
  obtain ⟨A, B, rfl⟩ := h
  rw [List.append_assoc, predCount_mid]
  exact check v hv _ (fn_mem_maps _)

/-- The end of `word T`, and what it becomes as long as there are white cells in front of it. -/
private def ends : List (List Bool) :=
  [[true, true, true, false, false, false, false, false],
    [true, true, false, false, true, false, false, false],
    [true, true, false, true, true, true, true, false]]

/-- A ring that contains `2 * k` white cells and one of these words behind them has exactly one
predecessor after each of the ticks `1, …, k + 1`. -/
private theorem one_pred_repeat {v : List Bool} (hv : v ∈ ends) :
    ∀ {j k : Nat} {x : List Bool}, j ≤ k → List.replicate (2 * k) false ++ v <:+: x →
      predCount (Nat.repeat step (j + 1) x) = 1
  | 0, _, _, _, h =>
    have run : ∀ v ∈ ends, lin v ∈ runs := by decide
    one_pred (run v hv) (step_infix ((List.suffix_append _ _).isInfix.trans h))
  | j + 1, k + 1, x, hj, h => by
    have next : ∀ v ∈ ends, lin (false :: false :: v) ∈ ends := by decide
    rw [← repeat_step]
    refine one_pred_repeat (next v hv) (Nat.le_of_succ_le_succ hj) ?_
    rw [← lin_zeros]
    exact step_infix h

private theorem eq_of_step_eq {N : Nat} {x v : List Bool} (hN : 1 ≤ N) (hx : x ∈ regs N)
    (hv : v ∈ regs N) (one : predCount (step x) = 1) (e : step v = step x) : v = x := by
  obtain ⟨L, -, len, mem⟩ := hasPreds (step x) (ne_nil_of_mem_regs hN (repeat_mem hx 1))
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (len.trans one)
  have l {u : List Bool} (hu : u ∈ regs N) : u.length = (step x).length :=
    (mem_regs.1 hu).trans (mem_regs.1 (repeat_mem hx 1)).symm
  exact (List.mem_singleton.1 ((mem v).2 ⟨l hv, e⟩)).trans
    (List.mem_singleton.1 ((mem x).2 ⟨l hx, rfl⟩)).symm

/-- No other ring turns into the same ring as `w` in at most `T + 1` ticks if `w` contains
`word T`. -/
private theorem eq_of_repeat_eq {N T : Nat} {w v : List Bool} (hN : 1 ≤ N) (hw : w ∈ regs N)
    (hv : v ∈ regs N) (h : word T <:+: w) :
    ∀ t ≤ T + 1, Nat.repeat step t v = Nat.repeat step t w → v = w
  | 0, _, e => e
  | t + 1, ht, e => eq_of_repeat_eq hN hw hv h t (by omega)
      (eq_of_step_eq hN (repeat_mem hw t) (repeat_mem hv t)
        (one_pred_repeat (by decide) (Nat.le_of_succ_le_succ ht) h) e)

/-! ### Overwriting a slot -/

private theorem fn_word : ∀ T, fn (word T) = fn (word 0) ∨ fn (word T) = fn (word 1)
  | 0 => .inl rfl
  | 1 => .inr rfl
  | T + 2 => by
    rw [show word (T + 2) = [false, false] ++ ([false, false] ++ word T) from rfl, fn_append,
      fn_append]
    rcases fn_word T with e | e <;> rw [e] <;> exact .inr (by decide)

/-- Every word `u` in a ring without a predecessor can be replaced by one that contains `word T`
so that the new ring has no predecessor either. -/
private theorem overwrite (T : Nat) {A u B : List Bool} (h : predCount (A ++ (u ++ B)) = 0) :
    ∃ a b c, predCount (A ++ (([a] ++ (word T ++ [b, c])) ++ B)) = 0 := by
  have check : ∀ w ∈ [word 0, word 1], ∀ f ∈ maps, ∀ g ∈ maps, (f.comp g).fix = 0 →
      ∃ a b c, (((fn [a]).comp ((fn w).comp (fn [b, c]))).comp g).fix = 0 := by decide +kernel
  rw [predCount_mid] at h
  obtain ⟨w, hw, e⟩ : ∃ w ∈ [word 0, word 1], fn (word T) = fn w := by simpa using fn_word T
  obtain ⟨a, b, c, h⟩ := check w hw _ (fn_mem_maps u) _ (fn_mem_maps (B ++ A)) h
  exact ⟨a, b, c, by rw [predCount_mid, fn_append, fn_append, e, h]⟩

/-! ### Few rings avoid the word -/

/-- `word T` stands in slot `i`, one cell after its beginning. A slot has `2 * T + 11` cells. -/
private def marked (T i : Nat) (z : List Bool) : Prop := word T <+: z.drop (i * (2 * T + 11) + 1)

private instance (T i : Nat) (z : List Bool) : Decidable (marked T i z) :=
  inferInstanceAs (Decidable (_ <+: _))

/-- The number of rings of `N` cells without a predecessor and without a mark in the first `q`
slots. -/
private def clear (T N q : Nat) : Nat :=
  (regs N).countP fun z => predCount z == 0 && decide (∀ i, i < q → ¬ marked T i z)

private theorem marked_congr {T i : Nat} {A X : List Bool} (Y : List Bool)
    (h : i * (2 * T + 11) + (2 * T + 11) ≤ A.length) (m : marked T i (A ++ X)) :
    marked T i (A ++ Y) := by
  rw [marked, List.drop_append_of_le_length (by omega)] at m ⊢
  exact (List.prefix_of_prefix_length_le m (List.prefix_append _ _) (by simp [word]; omega)).trans
    (List.prefix_append _ _)

/-- At least the share `2 ^ -(2 * T + 11)` of these rings has a mark in the next slot. -/
private theorem clear_succ {T N q : Nat} (h : q * (2 * T + 11) + (2 * T + 11) ≤ N) :
    clear T N q + 2 ^ (2 * T + 11) * clear T N (q + 1) ≤ 2 ^ (2 * T + 11) * clear T N q := by
  let Y := (regs N).filter fun z =>
    predCount z == 0 && decide (∀ i, i < q → ¬ marked T i z) && decide (marked T q z)
  have split : clear T N q = Y.length + clear T N (q + 1) := by
    rw [clear, List.countP_eq_countP_filter_add _ _ fun z => decide (marked T q z),
      List.countP_filter, List.countP_filter, ← List.countP_eq_length_filter, clear]
    congr 1
    refine List.countP_congr fun z _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      and_assoc, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
  have cover : clear T N q ≤ 2 ^ (2 * T + 11) * Y.length := by
    let Z := Y.flatMap fun z => (regs (2 * T + 11)).map fun u =>
      z.take (q * (2 * T + 11)) ++ (u ++ z.drop (q * (2 * T + 11) + (2 * T + 11)))
    have : Z.length = 2 ^ (2 * T + 11) * Y.length := by
      simp only [Z, List.length_flatMap, List.length_map, length_regs, List.map_const',
        List.sum_replicate_nat, Nat.mul_comm]
    rw [← this, clear, List.countP_eq_length_filter]
    refine ((nodup_regs N).sublist List.filter_sublist).length_le_of_subset fun w hw => ?_
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, mem_regs] at hw
    obtain ⟨A, u, B, rfl, hA, hu⟩ : ∃ A u B, w = A ++ (u ++ B) ∧
        A.length = q * (2 * T + 11) ∧ u.length = 2 * T + 11 :=
      ⟨w.take (q * (2 * T + 11)), (w.drop (q * (2 * T + 11))).take (2 * T + 11),
        w.drop (q * (2 * T + 11) + (2 * T + 11)),
        by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
        by simp; omega, by simp; omega⟩
    obtain ⟨len, no, free⟩ := hw
    obtain ⟨a, b, c, hz⟩ := overwrite T no
    have hv : ([a] ++ (word T ++ [b, c])).length = 2 * T + 11 := by simp [word]
    refine List.mem_flatMap.2 ⟨A ++ (([a] ++ (word T ++ [b, c])) ++ B),
      List.mem_filter.2 ⟨mem_regs.2 ?_, ?_⟩, List.mem_map.2 ⟨u, mem_regs.2 hu, ?_⟩⟩
    · simp only [List.length_append, hu, hv] at len ⊢; exact len
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hz, fun i hi m => free i hi (marked_congr _ ?_ m)⟩, ?_⟩
      · rw [hA, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      · rw [marked, ← List.drop_drop, List.drop_left' hA]
        exact ⟨[b, c] ++ B, by simp⟩
    · rw [List.take_left' hA, ← List.drop_drop, List.drop_left' hA, List.drop_left' hv]
  rw [split, Nat.mul_add, ← split]
  exact Nat.add_le_add_right cover _

private theorem decay {m n : Nat} {a : Nat → Nat}
    (h : ∀ q, q < n → a q + (m + 1) * a (q + 1) ≤ (m + 1) * a q) :
    ∀ q, q ≤ n → (m + 1) ^ q * a q ≤ m ^ q * a 0
  | 0, _ => by simp
  | q + 1, hq => by
    have s := h q hq
    rw [Nat.succ_mul m (a q), Nat.add_comm] at s
    have s := Nat.mul_le_mul_left ((m + 1) ^ q) (Nat.le_of_add_le_add_right s)
    have r := Nat.mul_le_mul_left m (decay h q (Nat.le_of_succ_le hq))
    rw [Nat.pow_succ, Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans s (by rwa [Nat.mul_left_comm])

private theorem clear_small (T : Nat) {N : Nat} (hN : 1 ≤ N) :
    (2 ^ (2 * T + 11)) ^ (N / (2 * T + 11)) * clear T N (N / (2 * T + 11)) ≤
      (2 ^ (2 * T + 11) - 1) ^ (N / (2 * T + 11)) * lost 1 N := by
  have start : clear T N 0 = lost 1 N := List.countP_congr fun w hw => by
    rw [Bool.not_eq_true', reached_one hN hw]; simp
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (2 * T + 11) = m + 1 :=
    ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [hm, Nat.add_sub_cancel, ← start]
  refine decay (fun i hi => ?_) _ (Nat.le_refl _)
  rw [← hm]
  refine clear_succ ?_
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self _ _)

/-- The rings without a predecessor that have a mark turn into different rings, and all of these
are lost in the next tick. -/
private theorem lost_succ_ge {N t T : Nat} (hN : 1 ≤ N) (ht : t ≤ T + 1) (q : Nat) :
    lost t N + lost 1 N ≤ lost (t + 1) N + clear T N q := by
  rw [lost_succ t, Nat.add_assoc]
  refine Nat.add_le_add_left ?_ _
  rw [show lost 1 N = _ from
    List.countP_eq_countP_filter_add _ _ fun w => decide (∃ i, i < q ∧ marked T i w),
    List.countP_filter, List.countP_filter]
  have inside {w : List Bool} (h : ∃ i, i < q ∧ marked T i w) : word T <:+: w :=
    let ⟨_, _, h⟩ := h
    h.isInfix.trans (List.drop_suffix _ _).isInfix
  refine Nat.add_le_add ?_ (List.countP_mono_left fun w hw h => ?_)
  · rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      ← List.length_map (f := Nat.repeat step t)]
    refine (nodup_map_of_inj _ ((nodup_regs N).sublist List.filter_sublist)
      fun w hw v hv e => ?_).length_le_of_subset fun y hy => ?_
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw hv
      exact eq_of_repeat_eq hN hv.1 hw.1 (inside hv.2.2) t ht e
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw ⊢
      refine ⟨repeat_mem hw.1 t, reached_iff.2 ⟨w, hw.1, rfl⟩, Bool.eq_false_iff.2 fun h => ?_⟩
      obtain ⟨v, hv, e⟩ := reached_iff.1 h
      rw [← repeat_step] at e
      have := eq_of_repeat_eq hN hw.1 (repeat_mem hv 1) (inside hw.2.2) t ht e
      exact Bool.false_ne_true (hw.2.1.symm.trans (reached_iff.2 ⟨v, hv, this⟩))
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      beq_iff_eq, not_exists, not_and] at h ⊢
    exact ⟨(reached_one hN hw).1 h.1, h.2⟩

/-! ### The law -/

/-- The number of rings that the first tick loses. -/
theorem lost_one {N : Nat} (hN : 1 ≤ N) :
    2 * lost 1 N + 2 * (if N % 3 = 0 then 1 else 0) = powerSum N + 1 := by
  rw [← numWithPreds_zero_eq_powerSum N hN]
  exact congrArg (2 * · + _) (List.countP_congr fun y hy => by
    rw [Bool.not_eq_true', reached_one hN hy, beq_iff_eq])

private theorem lost_zero (N : Nat) : lost 0 N = 0 := by simp [lost, reached, Nat.repeat]

/-- Every tick loses as many rings as the first: tick `t + 1` loses at most `lost 1 N` rings, and
what is missing from this number is at most the share `(1 - 2 ^ -L) ^ (N / L)` of it. -/
theorem every_tick {t T L N : Nat} (ht : t ≤ T) (hL : L = 2 * T + 9) (hN : 1 ≤ N) :
    lost (t + 1) N ≤ lost t N + lost 1 N ∧
    (2 ^ L) ^ (N / L) * (lost t N + lost 1 N - lost (t + 1) N) ≤
      (2 ^ L - 1) ^ (N / L) * lost 1 N := by
  refine ⟨lost_succ_le t N, ?_⟩
  rcases T with _ | T
  · obtain rfl := Nat.le_zero.1 ht
    simp [lost_zero]
  obtain rfl : L = 2 * T + 11 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.2 (lost_succ_ge hN ht _)))
    (clear_small T hN)

/-- In `t` ticks at most `t * lost 1 N` rings are lost, and what is missing from this number is at
most the share `(1 - 2 ^ -L) ^ (N / L)` of it. -/
theorem total_loss {t L N : Nat} (hL : L = 2 * t + 7) (hN : 1 ≤ N) :
    lost t N ≤ t * lost 1 N ∧
    (2 ^ L) ^ (N / L) * (t * lost 1 N - lost t N) ≤ (2 ^ L - 1) ^ (N / L) * (t * lost 1 N) := by
  have le : ∀ t, lost t N ≤ t * lost 1 N := fun t => by
    induction t with
    | zero => simp [lost_zero]
    | succ t ih =>
      rw [Nat.succ_mul]; exact Nat.le_trans (lost_succ_le t N) (Nat.add_le_add_right ih _)
  refine ⟨le t, ?_⟩
  rcases t with _ | _ | T
  · simp
  · simp
  obtain rfl : L = 2 * T + 11 := by omega
  have ge : ∀ s, s ≤ T + 2 → s * lost 1 N ≤ lost s N + s * clear T N (N / (2 * T + 11)) :=
    fun s hs => by
      induction s with
      | zero => simp
      | succ s ih =>
        have a := ih (by omega)
        have b := lost_succ_ge hN (Nat.le_of_succ_le_succ hs) (N / (2 * T + 11))
        rw [Nat.succ_mul, Nat.succ_mul]
        omega
  have small := Nat.mul_le_mul_left (T + 2) (clear_small T hN)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (T + 2)] at small
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.2 (ge _ (Nat.le_refl _)))) small

end Rule30RingLoss

end Rule30Submission

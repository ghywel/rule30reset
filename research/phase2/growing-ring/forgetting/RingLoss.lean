import Ruliology.CellularAutomata.Rule30PredecessorCounts
import Ruliology.CellularAutomata.Rule30Jen

/-!
# Every tick of Rule 30 on a ring loses as many states as the first

`lost t N` is the number of rings of `N` cells that no ring turns into in `t` ticks.

* `lost_one_exact`: `2 * lost 1 N + 2 * [3 divides N] = 1 + p N`, where `p (N + 3) = p (N + 2) + 2 * p N` and `p` starts with `3, 1, 1`.
* `every_tick`: `lost t N ≤ t * lost 1 N`, and for fixed `t` the quotient `lost t N / lost 1 N` tends to `t`, with an error of at most
  a constant divided by `N`.

Compiles in 3 seconds at the verifier's commit 5fb5915, with the standard axioms only. Draft, not in the style of the kit.
-/

namespace Ruliology.CellularAutomata.Rule30RingLoss
open Rule30

/-- `t` ticks on a ring. -/
def run : Nat → List Bool → List Bool
  | 0, x => x
  | t + 1, x => step (run t x)

/-- Some ring turns into `y` in `t` ticks. -/
def reached (t : Nat) (y : List Bool) : Bool := (regs y.length).any fun x => run t x == y

/-- The number of rings of `N` cells that no ring turns into in `t` ticks. -/
def lost (t N : Nat) : Nat := (regs N).countP fun y => !reached t y

theorem length_run (x : List Bool) : ∀ t, (run t x).length = x.length
  | 0 => rfl
  | t + 1 => (length_step _).trans (length_run x t)

theorem run_add (x : List Bool) (s : Nat) : ∀ t, run (s + t) x = run t (run s x)
  | 0 => rfl
  | t + 1 => congrArg step (run_add x s t)

theorem reached_iff {t : Nat} {y : List Bool} : reached t y = true ↔ ∃ x, run t x = y := by
  simp only [reached, List.any_eq_true, mem_regs, beq_iff_eq]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, by rw [← h, length_run], h⟩⟩

/-- Each ring has one successor: a count over rings is the sum of the counts over the predecessors of each ring. -/
theorem sum_into (N : Nat) (p : List Bool → Bool) :
    ((regs N).map fun z => (regs N).countP fun x => p x && step x == z).sum = (regs N).countP p := by
  rw [sum_countP_swap, ← sum_map_ite]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hs : step x ∈ regs N := mem_regs.2 (by rw [length_step]; exact mem_regs.1 hx)
  have one := (nodup_regs N).count (a := step x)
  rw [ite_eq_left hs] at one
  cases p x
  · simp
  · rw [← one]
    exact List.countP_congr fun y _ => by rw [Bool.true_and, beq_iff_eq, beq_iff_eq, eq_comm]

/-- The rings that turn into `z` and were themselves reached in `t` ticks. -/
def into (N t : Nat) (z : List Bool) : Nat := (regs N).countP fun x => reached t x && step x == z

theorem into_pos {N t : Nat} {z : List Bool} (hz : z ∈ regs N) : reached (t + 1) z = true ↔ 0 < into N t z := by
  rw [reached_iff, into, List.countP_pos_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨run t x, mem_regs.2 ?_, by simp [run, reached_iff.2 ⟨x, rfl⟩]⟩
    rw [← mem_regs.1 hz, length_run, length_run]
  · rintro ⟨x, _, h⟩
    rw [Bool.and_eq_true, beq_iff_eq, reached_iff] at h
    obtain ⟨⟨w, rfl⟩, rfl⟩ := h
    exact ⟨w, rfl⟩

/-- What one more tick loses: of all predecessors of a ring that are still there, one is kept. -/
theorem lost_succ (t N : Nat) : lost (t + 1) N = lost t N + ((regs N).map fun z => into N t z - 1).sum := by
  have total (s : Nat) : (regs N).countP (reached s) + lost s N = (regs N).length := by
    rw [List.length_eq_countP_add_countP (reached s)]
    simp [lost]
  have a := total t
  have b := total (t + 1)
  have c : (regs N).countP (reached t) = ((regs N).map fun z => into N t z - 1).sum + (regs N).countP (reached (t + 1)) := by
    rw [← sum_into, ← sum_map_ite, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro z hz
    have := into_pos (t := t) hz
    show into N t z = _
    split <;> simp_all <;> omega
  omega

theorem lost_zero (N : Nat) : lost 0 N = 0 := by
  rw [lost, List.countP_eq_zero]
  intro y _
  have : reached 0 y = true := reached_iff.2 ⟨y, rfl⟩
  simp [this]

theorem sum_mono {β : Type} (f g : β → Nat) : ∀ Y : List β, (∀ y ∈ Y, f y ≤ g y) → (Y.map f).sum ≤ (Y.map g).sum
  | [], _ => Nat.le_refl _
  | y :: Y, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h y (by simp)) (sum_mono f g Y fun z hz => h z (by simp [hz]))

theorem lost_one (N : Nat) : lost 1 N = ((regs N).map fun z => into N 0 z - 1).sum := by
  rw [lost_succ, lost_zero, Nat.zero_add]

/-- No tick loses more rings than the first. -/
theorem lost_le (N : Nat) : ∀ t, lost t N ≤ t * lost 1 N
  | 0 => by rw [lost_zero]; omega
  | t + 1 => by
    rw [lost_succ, Nat.succ_mul]
    refine Nat.add_le_add (lost_le N t) ?_
    rw [lost_one]
    refine sum_mono _ _ _ fun z _ => Nat.sub_le_sub_right (List.countP_mono_left fun x _ h => ?_) 1
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨reached_iff.2 ⟨x, rfl⟩, h.2⟩


/-! ### What a later tick does not lose -/

theorem into_zero {N : Nat} (hN : 1 ≤ N) {z : List Bool} (hz : z ∈ regs N) : into N 0 z = predCount z := by
  rw [predCount_eq_countP z (ne_nil_of_mem_regs hN hz), mem_regs.1 hz]
  refine List.countP_congr fun x _ => ?_
  have : reached 0 x = true := reached_iff.2 ⟨x, rfl⟩
  rw [this, Bool.true_and]

/-- Rings with a predecessor count other than one, now and `i` ticks later. -/
def twice (i N : Nat) : Nat := (regs N).countP fun w => predCount w != 1 && predCount (run i w) != 1

theorem ancestor {N : Nat} (hN : 1 ≤ N) : ∀ {t : Nat} {x : List Bool}, x ∈ regs N → reached t x = false →
    ∃ i w, i < t ∧ w ∈ regs N ∧ run i w = x ∧ predCount w = 0
  | 0, x, _, h => by
    have : reached 0 x = true := reached_iff.2 ⟨x, rfl⟩
    rw [this] at h; exact absurd h (by decide)
  | t + 1, x, hx, h => by
    by_cases e : predCount x = 0
    · exact ⟨0, x, by omega, hx, rfl, e⟩
    · obtain ⟨L, -, len, mem⟩ := hasPreds x (ne_nil_of_mem_regs hN hx)
      obtain ⟨y, hy⟩ : ∃ y, y ∈ L := List.exists_mem_of_length_pos (by omega)
      obtain ⟨ly, rfl⟩ := (mem y).1 hy
      have hy' : y ∈ regs N := mem_regs.2 (ly.trans (mem_regs.1 hx))
      have : reached t y = false := by
        rw [← Bool.not_eq_true] at h ⊢
        intro r
        obtain ⟨w, rfl⟩ := reached_iff.1 r
        exact h (reached_iff.2 ⟨w, rfl⟩)
      obtain ⟨i, w, lt, hw, rfl, none⟩ := ancestor hN hy' this
      exact ⟨i + 1, w, by omega, hw, rfl, none⟩

/-- The rings that a later tick spares come from rings that are counted by `twice`. -/
theorem spared {N : Nat} (hN : 1 ≤ N) (t : Nat) :
    (regs N).countP (fun x => !reached t x && decide (2 ≤ predCount (step x))) ≤ ((List.range t).map fun i => twice (i + 1) N).sum := by
  let P (i : Nat) : List (List Bool) := (regs N).filter fun w => predCount w != 1 && predCount (run (i + 1) w) != 1
  have := Rule30Jen.length_le_of_subset (l₁ := (regs N).filter fun x => !reached t x && decide (2 ≤ predCount (step x)))
    (l₂ := (List.range t).flatMap fun i => (P i).map (run i)) ((nodup_regs N).sublist List.filter_sublist) fun x hx => by
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
      obtain ⟨hx, no, two⟩ := hx
      obtain ⟨i, w, lt, hw, rfl, none⟩ := ancestor hN hx no
      refine List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩⟩
      have : predCount (run (i + 1) w) ≠ 1 := by show predCount (step (run i w)) ≠ 1; omega
      simp [none, this]
  rw [← List.countP_eq_length_filter] at this
  refine Nat.le_trans this (Nat.le_of_eq ?_)
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.length_map, twice, List.countP_eq_length_filter]

/-- A later tick loses as many rings as the first one, up to the rings counted by `twice`. -/
theorem first_le {N : Nat} (hN : 1 ≤ N) (t : Nat) :
    lost 1 N + lost t N ≤ lost (t + 1) N + ((List.range t).map fun i => twice (i + 1) N).sum := by
  refine Nat.le_trans ?_ (Nat.add_le_add_left (spared hN t) _)
  rw [lost_succ t, lost_one, ← sum_into N (fun x => !reached t x && decide (2 ≤ predCount (step x))), Nat.add_assoc, ← sum_map_add, Nat.add_comm]
  refine Nat.add_le_add_left (sum_mono _ _ _ fun z hz => ?_) _
  have split : into N 0 z = into N t z + (regs N).countP fun x => !reached t x && step x == z := by
    show (regs N).countP _ = (regs N).countP _ + _
    generalize regs N = Y
    induction Y with
    | nil => rfl
    | cons x Y ih =>
      have : reached 0 x = true := reached_iff.2 ⟨x, rfl⟩
      simp only [List.countP_cons, this, Bool.true_and] at ih ⊢
      cases reached t x <;> simp <;> omega
  by_cases two : 2 ≤ predCount z
  · have same : ((regs N).countP fun x => (!reached t x && decide (2 ≤ predCount (step x))) && step x == z) =
        (regs N).countP fun x => !reached t x && step x == z := List.countP_congr fun x _ => by
      by_cases e : step x = z
      · simp [e, two]
      · simp [e]
    rw [same]; omega
  · rw [into_zero hN hz]; omega


/-! ### A word that leaves one predecessor after `i` ticks -/

/-- Three black cells, with room for `i` ticks. -/
def word (i : Nat) : List Bool := List.replicate (2 * i) false ++ [false, true, true, true, false, false, false, false, false]

/-- What `i` ticks leave of `word i`. -/
def rest : Nat → List Bool
  | 0 => [false, true, true, true, false, false, false, false, false]
  | i + 1 => lin (false :: false :: rest i)

theorem rest_succ : ∀ i, rest (i + 1) = [false, true, true, false, false, true, false, false, false] ∨
    rest (i + 1) = [false, true, true, false, true, true, true, true, false]
  | 0 => .inl rfl
  | i + 1 => by
    show lin (false :: false :: rest (i + 1)) = _ ∨ lin (false :: false :: rest (i + 1)) = _
    rcases rest_succ i with h | h <;> rw [h]
    · exact .inr rfl
    · exact .inl rfl

theorem lin_zeros (w : List Bool) : ∀ n, lin (List.replicate (n + 2) false ++ w) = List.replicate n false ++ lin (false :: false :: w)
  | 0 => rfl
  | n + 1 => by
    show rule false false false :: lin (List.replicate (n + 2) false ++ w) = false :: (List.replicate n false ++ _)
    rw [lin_zeros w n]; rfl

theorem lin_prefix : ∀ m B : List Bool, lin m <+: lin (m ++ B)
  | _ :: b :: c :: m, B => (List.prefix_cons_inj _).2 (lin_prefix (b :: c :: m) B)
  | [], _ | [_], _ | [_, _], _ => List.nil_prefix

theorem lin_infix {m x : List Bool} (h : m <:+: x) : lin m <:+: lin x := by
  obtain ⟨A, B, rfl⟩ := h
  rw [List.append_assoc]
  induction A with
  | nil => exact (lin_prefix m B).isInfix
  | cons _ A ih =>
    refine ih.trans ?_
    rw [List.cons_append]
    generalize A ++ (m ++ B) = l
    match l with
    | [] | [_] => exact List.nil_infix
    | b :: c :: l => exact (List.suffix_cons _ _).isInfix

theorem rest_infix (x : List Bool) : ∀ j k, word (k + j) <:+: x → List.replicate (2 * k) false ++ rest j <:+: run j x
  | 0, _, h => h
  | j + 1, k, h => by
    have := lin_infix (rest_infix x j (k + 1) (by rwa [show k + 1 + j = k + (j + 1) by omega]))
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, lin_zeros] at this
    refine this.trans (lin_infix ⟨[(run j x).getLastD false], [(run j x).headD false], ?_⟩)
    simp [ext]

theorem one_of_const {m y : List Bool} {s : State} (hm : fn m = (s, s, s, s)) (h : m <:+: y) : predCount y = 1 := by
  obtain ⟨A, B, rfl⟩ := h
  have const (t : State) (g : Fn) : Fn.comp (t, t, t, t) g = (t, t, t, t) := by
    have (x : State) : Fn.app (t, t, t, t) x = t := by rcases x with ⟨_ | _, _ | _⟩ <;> rfl
    simp [Fn.comp, Fn.ofFun, this]
  have one (t : State) : Fn.fix (t, t, t, t) = 1 := by rcases t with ⟨_ | _, _ | _⟩ <;> decide
  rw [predCount_eq, fn_append, fn_append, hm]
  show Fn.fix (Fn.comp ((fn A).app s, (fn A).app s, (fn A).app s, (fn A).app s) (fn B)) = 1
  rw [const, one]

theorem no_word {i : Nat} {w : List Bool} (hi : 1 ≤ i) (h : predCount (run i w) ≠ 1) : ¬ word i <:+: w := by
  intro hw
  have := rest_infix w i 0 (by rwa [Nat.zero_add])
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rcases rest_succ k with e | e <;> rw [e] at this
  · exact h (one_of_const (s := (false, false)) (by decide) this)
  · exact h (one_of_const (s := (false, false)) (by decide) this)


/-! ### The maps that occur -/

def grow (L : List Fn) : List Fn := (L ++ L.flatMap fun g => [(fn [false]).comp g, (fn [true]).comp g]).eraseDups

/-- All the maps `fn y`: there are 41. -/
def maps : List Fn := grow (grow (grow (grow (grow (grow (grow (grow [fn []])))))))

theorem maps_closed : ∀ g ∈ maps, (fn [false]).comp g ∈ maps ∧ (fn [true]).comp g ∈ maps := by decide +kernel

theorem mem_maps : ∀ y : List Bool, fn y ∈ maps
  | [] => by decide +kernel
  | b :: y => by
    have := maps_closed _ (mem_maps y)
    rw [show b :: y = [b] ++ y from rfl, fn_append]
    cases b
    · exact this.1
    · exact this.2

/-! ### Inserting the word -/

/-- Two more cells, one of them perhaps in front, that keep the number of predecessors away from one. -/
def pad (g : Fn) : List Bool × List Bool :=
  ([([], [false, false]), ([], [false, true]), ([true], [false]), ([true], [true])].find? fun c =>
    (g.comp (fn (c.1 ++ word 0 ++ c.2))).fix != 1).getD ([], [false, false])

theorem pad_ok : ∀ g ∈ maps, g.fix ≠ 1 → (g.comp (fn ((pad g).1 ++ word 0 ++ (pad g).2))).fix ≠ 1 := by decide +kernel

theorem pad_length (g : Fn) : (pad g).1.length ≤ 1 ∧ (pad g).1.length + (pad g).2.length = 2 := by
  have : pad g ∈ [(([] : List Bool), [false, false]), ([], [false, true]), ([true], [false]), ([true], [true])] := by
    unfold pad
    cases h : List.find? (fun c : List Bool × List Bool => (g.comp (fn (c.1 ++ word 0 ++ c.2))).fix != 1)
      [([], [false, false]), ([], [false, true]), ([true], [false]), ([true], [true])] with
    | none => simp
    | some c => exact List.mem_of_find?_eq_some h
  revert this
  generalize pad g = c
  intro this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem fn_word : ∀ i, fn (word i) = fn (word 0)
  | 0 => rfl
  | i + 1 => by
    rw [show word (i + 1) = [false, false] ++ word i from rfl, fn_append, fn_word i]
    decide

theorem length_word (i : Nat) : (word i).length = 2 * i + 9 := by simp [word]

/-- The ring `w` with `word i` inserted before cell `j`. -/
def insert (i j : Nat) (w : List Bool) : List Bool :=
  w.take j ++ ((pad (fn (w.drop j ++ w.take j))).1 ++ word i ++ (pad (fn (w.drop j ++ w.take j))).2) ++ w.drop j

theorem predCount_swap (l m : List Bool) : predCount (m ++ l) = predCount (l ++ m) := by
  rw [← rotate_append, predCount_rotate]

theorem insert_length {i j N : Nat} {w : List Bool} (hw : w.length = N) (hj : j ≤ N) : (insert i j w).length = N + (2 * i + 11) := by
  have := (pad_length (fn (w.drop j ++ w.take j))).2
  simp only [insert, List.length_append, List.length_take, List.length_drop, length_word, hw]
  omega

theorem insert_ne (i j : Nat) {w : List Bool} (h : predCount w ≠ 1) : predCount (insert i j w) ≠ 1 := by
  have h' : (fn (w.drop j ++ w.take j)).fix ≠ 1 := by
    rw [← predCount_eq, predCount_swap, List.take_append_drop]; exact h
  have := pad_ok _ (mem_maps _) h'
  rw [insert, List.append_assoc, predCount_swap, List.append_assoc, predCount_swap, predCount_eq, fn_append]
  generalize pad (fn (w.drop j ++ w.take j)) = c at this ⊢
  rwa [fn_append (c.1 ++ word i), fn_append c.1, fn_word, ← fn_append, ← fn_append]

theorem insert_cut (i : Nat) {j N : Nat} {w : List Bool} (hw : w.length = N) (hj : j ≤ N) :
    (insert i j w).take j = w.take j ∧ (insert i j w).drop (j + (2 * i + 11)) = w.drop j := by
  have := (pad_length (fn (w.drop j ++ w.take j))).2
  have l : (w.take j).length = j := by simp; omega
  constructor
  · rw [insert, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [insert, List.drop_append_of_le_length (by simp [length_word]; omega), List.drop_eq_nil_of_le (by simp [length_word]; omega), List.nil_append]

theorem insert_inj {i j N : Nat} {w v : List Bool} (hw : w.length = N) (hv : v.length = N) (hj : j ≤ N) (h : insert i j w = insert i j v) :
    w = v := by
  rw [← List.take_append_drop j w, ← List.take_append_drop j v, ← (insert_cut i hw hj).1, ← (insert_cut i hw hj).2, h, (insert_cut i hv hj).1,
    (insert_cut i hv hj).2]

/-- `word i` starts at cell `k` or `k + 1`. -/
def hit (i : Nat) (y : List Bool) (k : Nat) : Bool := (word i).isPrefixOf (y.drop k) || (word i).isPrefixOf (y.drop (k + 1))

theorem insert_hit (i : Nat) {j N : Nat} {w : List Bool} (hw : w.length = N) (hj : j ≤ N) : hit i (insert i j w) j = true := by
  have l : (w.take j).length = j := by simp; omega
  have le := (pad_length (fn (w.drop j ++ w.take j))).1
  have e : (insert i j w).drop j = (pad (fn (w.drop j ++ w.take j))).1 ++ (word i ++ ((pad (fn (w.drop j ++ w.take j))).2 ++ w.drop j)) := by
    rw [insert, List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega)]
    simp
  rw [hit, Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix, ← List.drop_drop, e]
  rcases h : (pad (fn (w.drop j ++ w.take j))).1 with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact .inl (List.prefix_append _ _)
  · exact .inr (List.prefix_append _ _)
  · rw [h] at le; simp at le

theorem count_range {N a b : Nat} {q : Nat → Bool} (h : ∀ k, q k = true → a ≤ k ∧ k < a + b) : (List.range N).countP q ≤ b := by
  rw [List.countP_eq_length_filter]
  have := Rule30Jen.length_le_of_subset (l₁ := (List.range N).filter q) (l₂ := List.range' a b)
    (List.nodup_range.sublist List.filter_sublist) fun k hk => List.mem_range'_1.2 (h k (List.mem_filter.1 hk).2)
  rwa [List.length_range'] at this

/-- If `w` does not contain the word, the inserted copy is almost the only one. -/
theorem insert_few {i j N : Nat} {w : List Bool} (hw : w.length = N) (hj : j ≤ N) (no : ¬ word i <:+: w) :
    (List.range N).countP (hit i (insert i j w)) ≤ 4 * i + 20 := by
  have len := (pad_length (fn (w.drop j ++ w.take j))).2
  have l : (w.take j).length = j := by simp; omega
  have at' (k : Nat) (h : word i <+: (insert i j w).drop k) : j < k + (2 * i + 9) ∧ k < j + (2 * i + 11) := by
    refine ⟨Classical.byContradiction fun c => no ?_, Classical.byContradiction fun c => no ?_⟩
    · rw [insert, List.append_assoc, List.drop_append_of_le_length (by omega)] at h
      have := List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by rw [length_word, List.length_drop]; omega)
      exact (this.isInfix.trans (List.drop_suffix _ _).isInfix).trans (List.take_prefix _ _).isInfix
    · obtain ⟨m, rfl⟩ : ∃ m, k = j + (2 * i + 11) + m := ⟨k - (j + (2 * i + 11)), by omega⟩
      rw [← List.drop_drop, (insert_cut i hw hj).2] at h
      exact (h.isInfix.trans (List.drop_suffix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
  refine count_range (a := j - (2 * i + 9)) fun k hk => ?_
  rw [hit, Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix] at hk
  rcases hk with h | h
  · have := at' _ h; omega
  · have := at' _ h; omega


/-! ### Counting in two ways -/

/-- The rings of `N` cells whose number of predecessors is not one. -/
def clean (N : Nat) : Nat := (regs N).countP fun y => predCount y != 1

theorem sum_const_mul {β : Type} (b : Nat) (p : β → Bool) : ∀ Y : List β, (Y.map fun y => if p y then b else 0).sum = b * Y.countP p
  | [] => rfl
  | y :: Y => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_const_mul b p Y]
    split <;> simp [Nat.mul_add, Nat.add_comm]

/-- Few rings have a predecessor count other than one both now and `i` ticks later. -/
theorem twice_le {i N : Nat} (hi : 1 ≤ i) : N * twice i N ≤ (4 * i + 20) * clean (N + (2 * i + 11)) := by
  let G (y : List Bool) : Bool := predCount y != 1 && decide ((List.range N).countP (hit i y) ≤ 4 * i + 20)
  have each (j : Nat) (hj : j ∈ List.range N) : twice i N ≤ (regs (N + (2 * i + 11))).countP fun y => G y && hit i y j := by
    have hj := List.mem_range.1 hj
    rw [twice, List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_map (f := insert i j)]
    refine Rule30Jen.length_le_of_subset (nodup_map_of_inj _ ((nodup_regs N).sublist List.filter_sublist) fun w hw v hv h => ?_) fun y hy => ?_
    · exact insert_inj (mem_regs.1 (List.mem_filter.1 hw).1) (mem_regs.1 (List.mem_filter.1 hv).1) (by omega) h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hw, h⟩ := List.mem_filter.1 hw
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      refine List.mem_filter.2 ⟨mem_regs.2 (insert_length (mem_regs.1 hw) (by omega)), ?_⟩
      simp only [G, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨insert_ne i j h.1, insert_few (mem_regs.1 hw) (by omega) (no_word hi h.2)⟩, insert_hit i (mem_regs.1 hw) (by omega)⟩
  calc N * twice i N = ((List.range N).map fun _ => twice i N).sum := by simp [List.map_const', List.sum_replicate_nat]
    _ ≤ ((List.range N).map fun j => (regs (N + (2 * i + 11))).countP fun y => G y && hit i y j).sum := sum_mono _ _ _ each
    _ = ((regs (N + (2 * i + 11))).map fun y => (List.range N).countP fun j => G y && hit i y j).sum := sum_countP_swap _ _ _
    _ ≤ ((regs (N + (2 * i + 11))).map fun y => if predCount y != 1 then 4 * i + 20 else 0).sum := sum_mono _ _ _ fun y _ => by
      cases h : G y
      · simp
      · simp only [G, Bool.and_eq_true, decide_eq_true_eq] at h
        simpa [h.1] using h.2
    _ = (4 * i + 20) * clean (N + (2 * i + 11)) := sum_const_mul _ _ _

/-! ### The recurrences -/

/-- The sum of a weight over all rings. -/
def total (f : Fn → Nat) (N : Nat) : Nat := ((regs N).map fun y => f (fn y)).sum

/-- The weight of a ring after one more cell. -/
def next (f : Fn → Nat) (g : Fn) : Nat := f ((fn [false]).comp g) + f ((fn [true]).comp g)

theorem total_succ (f : Fn → Nat) (N : Nat) : total f (N + 1) = total (next f) N := by
  have e (b : Bool) (y : List Bool) : fn (b :: y) = (fn [b]).comp (fn y) := fn_append [b] y
  simp only [total, regs, List.map_append, List.sum_append, List.map_map, next, sum_map_add]
  congr 2
  · exact List.map_congr_left fun y _ => congrArg f (e false y)
  · exact List.map_congr_left fun y _ => congrArg f (e true y)

theorem total_congr {f g : Fn → Nat} (h : ∀ m ∈ maps, f m = g m) (N : Nat) : total f N = total g N :=
  congrArg List.sum (List.map_congr_left fun y _ => h _ (mem_maps y))

theorem total_add (f g : Fn → Nat) (N : Nat) : total (fun m => f m + g m) N = total f N + total g N := sum_map_add _ _ _

theorem total_mul (c : Nat) (f : Fn → Nat) (N : Nat) : total (fun m => c * f m) N = c * total f N := by
  simp only [total]
  generalize regs N = Y
  induction Y with
  | nil => rfl
  | cons y Y ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

def one (g : Fn) : Nat := if g.fix ≠ 1 then 1 else 0

theorem clean_eq (N : Nat) : clean N = total one N := by
  rw [clean, ← sum_map_ite]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp [one, predCount_eq]

theorem clean_rec (N : Nat) : clean (N + 5) = 3 * clean (N + 2) + 2 * clean (N + 1) + 2 * clean N := by
  simp only [clean_eq, total_succ, ← total_mul, ← total_add]
  exact total_congr (by decide +kernel) N

theorem clean_succ : ∀ N, clean (N + 1) ≤ 3 * clean N
  | 0 | 1 | 2 | 3 | 4 => by decide +kernel
  | N + 5 => by
    have a := clean_succ N
    have b := clean_succ (N + 1)
    have c := clean_succ (N + 2)
    have r := clean_rec N
    have s := clean_rec (N + 1)
    simp only [show N + 1 + 5 = N + 5 + 1 by omega, show N + 1 + 2 = N + 2 + 1 by omega] at s
    omega

theorem clean_add (N : Nat) : ∀ k, clean (N + k) ≤ 3 ^ k * clean N
  | 0 => by simp
  | k + 1 => by
    refine Nat.le_trans (clean_succ (N + k)) ?_
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ k), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (clean_add N k)


/-! ### One tick, exactly -/

theorem lost_one_eq {N : Nat} (hN : 1 ≤ N) : lost 1 N = numWithPreds 0 N := by
  refine List.countP_congr fun y hy => ?_
  have := into_pos (t := 0) hy
  rw [into_zero hN hy] at this
  cases h : reached 1 y
  · simp; exact Classical.byContradiction fun c => by rw [this.2 (by omega)] at h; cases h
  · have := this.1 h
    simp; omega

theorem clean_split {N : Nat} (hN : 1 ≤ N) : clean N = numWithPreds 0 N + numWithPreds 2 N + numWithPreds 3 N := by
  have a := numWithPreds_total N hN
  have b : (regs N).countP (fun y => predCount y == 1) + clean N = (regs N).length := by
    rw [List.length_eq_countP_add_countP (fun y => predCount y == 1)]
    refine congrArg _ (List.countP_congr fun y _ => by simp)
  rw [length_regs] at b
  unfold numWithPreds at a ⊢
  omega

theorem clean_le {N : Nat} (hN : 1 ≤ N) : clean N ≤ 2 * lost 1 N := by
  have a := numWithPreds_zero N hN
  have b := numWithPreds_three N hN
  rw [clean_split hN, lost_one_eq hN]
  omega

/-- The sums of the `N`-th powers of the roots of `x ^ 3 = x ^ 2 + 2`. -/
def powers : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | N + 3 => powers (N + 2) + 2 * powers N

/-- The number of ordered pairs of different rings with the same successor. -/
def two (g : Fn) : Nat := g.fix * (g.fix - 1)

theorem pairs_rec (N : Nat) : total two (N + 6) + total two (N + 4) + 2 * total two (N + 2) = 2 * total two (N + 5) + 2 * total two (N + 3) := by
  simp only [total_succ, ← total_mul, ← total_add]
  exact total_congr (by decide +kernel) N

theorem pairs_eq : ∀ N, 1 ≤ N → total two N = powers N + 1
  | 0, h => by omega
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => by decide +kernel
  | N + 7, _ => by
    have a := pairs_rec (N + 1)
    have b := pairs_eq (N + 6) (by omega)
    have c := pairs_eq (N + 5) (by omega)
    have d := pairs_eq (N + 4) (by omega)
    have e := pairs_eq (N + 3) (by omega)
    simp only [show N + 1 + 6 = N + 7 by omega, show N + 1 + 4 = N + 5 by omega, show N + 1 + 2 = N + 3 by omega, show N + 1 + 5 = N + 6 by omega,
      show N + 1 + 3 = N + 4 by omega] at a
    rw [b, c, d, e] at a
    simp only [powers] at a ⊢
    omega

/-- In one tick exactly `(1 + p N) / 2` rings of `N` cells are lost, one less if `3` divides `N`. -/
theorem lost_one_exact {N : Nat} (hN : 1 ≤ N) : 2 * lost 1 N + 2 * (if N % 3 = 0 then 1 else 0) = powers N + 1 := by
  have a := numWithPreds_zero N hN
  have b := numWithPreds_three N hN
  have c : total two N = 2 * numWithPreds 2 N + 6 * numWithPreds 3 N := by
    unfold total numWithPreds
    have le : ∀ y ∈ regs N, predCount y ≤ 3 := fun y hy => predCount_le_three y (ne_nil_of_mem_regs hN hy)
    revert le
    generalize regs N = Y
    intro le
    induction Y with
    | nil => rfl
    | cons y Y ih =>
      have ih := ih fun z hz => le z (by simp [hz])
      have hy := le y (by simp)
      simp only [List.map_cons, List.sum_cons, List.countP_cons, two, ← predCount_eq, beq_iff_eq] at ih ⊢
      rw [ih]
      rcases (show predCount y = 0 ∨ predCount y = 1 ∨ predCount y = 2 ∨ predCount y = 3 by omega) with e | e | e | e <;> simp [e] <;> omega
  rw [← pairs_eq N hN, c, lost_one_eq hN]
  omega

/-! ### Every tick -/

/-- Every tick loses as many rings as the first. The number of rings of `N` cells that are lost after `t` ticks is at most `t` times the
number lost after one tick, and the quotient of the two tends to `t` as `N` grows. -/
theorem every_tick (t : Nat) : ∃ K, ∀ N, 1 ≤ N → lost t N ≤ t * lost 1 N ∧ N * (t * lost 1 N) ≤ N * lost t N + K * lost 1 N := by
  have rare (t : Nat) : ∃ K, ∀ N, 1 ≤ N → N * ((List.range t).map fun i => twice (i + 1) N).sum ≤ K * lost 1 N := by
    induction t with
    | zero => exact ⟨0, fun N _ => by simp⟩
    | succ t ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K + (4 * (t + 1) + 20) * (3 ^ (2 * (t + 1) + 11) * 2), fun N hN => ?_⟩
      rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, Nat.add_mul]
      refine Nat.add_le_add (hK N hN) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      refine Nat.le_trans (twice_le (by omega)) ?_
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (clean_add N _) (Nat.mul_le_mul_left _ (clean_le hN)))
  suffices ∃ K, ∀ N, 1 ≤ N → N * (t * lost 1 N) ≤ N * lost t N + K * lost 1 N from
    this.imp fun K h N hN => ⟨lost_le N t, h N hN⟩
  induction t with
  | zero => exact ⟨0, fun N _ => by simp⟩
  | succ t ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨L, hL⟩ := rare t
    refine ⟨K + L, fun N hN => ?_⟩
    have a := hK N hN
    have b := hL N hN
    have c := Nat.mul_le_mul_left N (first_le hN t)
    rw [Nat.mul_add, Nat.mul_add] at c
    rw [Nat.succ_mul, Nat.mul_add, Nat.add_mul]
    omega

end Ruliology.CellularAutomata.Rule30RingLoss

#print axioms Ruliology.CellularAutomata.Rule30RingLoss.lost_one_exact
#print axioms Ruliology.CellularAutomata.Rule30RingLoss.every_tick

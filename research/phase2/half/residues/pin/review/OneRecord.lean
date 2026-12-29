module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# One record of births, lives and deaths, and two answers about the centre

A claimed history of the single black cell may let the wrong old black cells survive, and nothing else.
Every white cell follows Rule 30, no two adjacent black cells both survive, everything outside
`[-198, 131]` follows Rule 30, and every row has the number of black cells and the sum of their
positions that Rule 30 gives from the row before (`Passes`). The first 481 ticks are genuine.

Its record says, for each tick and each of the four events white to white, white to black, black to
white and black to black, how many cells had it and the sum of their positions (`record`).

* `one_record`: histories for all sequences of choices share one record.
* `one_record_every_density`: that record belongs to a centre that is white from tick 508 on, and for
  every fraction `a / q` strictly between 0 and 1 to a centre that is not eventually periodic and has
  density `a / q`.
* `record_decides_neither`: so the record leaves open whether the centre is eventually periodic and
  whether its density is one half.

**Construction.** The interval holds a strip of 5 cells and thirteen strips of 25 cells, all with a
black eastern cell. That cell hides the cell east of it, so a strip depends only on the cell to its
west. The first strip meets Rule 30's true western neighbour. It keeps the number of black cells but
can put the sum of the positions up by 0, 1 or 2 (`pin_fair`). Nine strips run through loops of nine
ticks from one state, one of them starting afresh on each tick, and each start takes 0, 1 or 2 off
the sum as needed (`serve_first`). The other four carry the choices. In each block one pair stays on
a white centre and the other visits a black one, and the two pairs have the same sum of origins, so
exchanging them does not change the record (`record_swap`). Blocks get longer, which gives the
densities.

These are not Rule 30 histories, and nothing here says what the true centre column does.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EventRecord

open Rule30Jen Rule30Realization Rule30Prize

/-! ### Claimed histories and their records -/

/-- The sum of `f` over the `n` positions from `a` on. -/
def total (f : Int → Int) (a : Int) : Nat → Int
  | 0 => 0
  | n + 1 => total f a n + f (a + n)

/-- `1` for a black cell. -/
def ind (b : Bool) : Int := if b then 1 else 0

/-- A claimed step from the row `x` at tick `t` to the row `y`. White cells follow Rule 30, no two
adjacent black cells both stay black, every cell outside `[-198, 131]` follows Rule 30, and the
number of black cells and the sum of their positions are those of the true next row of `x`. -/
structure Passes (t : Nat) (x y : Int → Bool) : Prop where
  white : ∀ i, x i = false → y i = evol x 1 i
  apart : ∀ i, ¬(x i = true ∧ x (i + 1) = true ∧ y i = true ∧ y (i + 1) = true)
  outside : ∀ i, i < -198 ∨ 131 < i → y i = evol x 1 i
  count : total (fun i => ind (y i)) (-(t + 1)) (2 * t + 3) =
    total (fun i => ind (evol x 1 i)) (-(t + 1)) (2 * t + 3)
  sum : total (fun i => i * ind (y i)) (-(t + 1)) (2 * t + 3) =
    total (fun i => i * ind (evol x 1 i)) (-(t + 1)) (2 * t + 3)

/-- The number and the sum of the positions of the cells that go from colour `p` to colour `q`. -/
def record (t : Nat) (x y : Int → Bool) (p q : Bool) : Int × Int :=
  (total (fun i => ind (x i == p && y i == q)) (-(t + 1)) (2 * t + 3),
   total (fun i => i * ind (x i == p && y i == q)) (-(t + 1)) (2 * t + 3))

/-! ### Sums -/

theorem total_congr {f g : Int → Int} {a : Int} :
    ∀ n : Nat, (∀ j : Nat, j < n → f (a + j) = g (a + j)) → total f a n = total g a n
  | 0, _ => rfl
  | n + 1, h => by
    show total f a n + _ = total g a n + _
    rw [total_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem total_add (f : Int → Int) (a : Int) (m : Nat) :
    ∀ n : Nat, total f a (m + n) = total f a m + total f (a + m) n
  | 0 => by simp [total]
  | n + 1 => by
    show total f a (m + n) + f (a + (m + n : Nat)) = total f a m + (total f (a + m) n + f (a + m + n))
    rw [total_add f a m n, show a + ((m + n : Nat) : Int) = a + m + n by omega]; omega

theorem total_plus (f g : Int → Int) (a : Int) : ∀ n : Nat,
    total (fun i => f i + g i) a n = total f a n + total g a n
  | 0 => rfl
  | n + 1 => by simp only [total, total_plus f g a n]; omega

/-- Moving the origin of a sum of positions. -/
theorem total_shift (g : Int → Int) (a : Int) : ∀ n : Nat,
    total (fun i => i * g i) a n = a * total g a n + total (fun j => j * g (a + j)) 0 n
  | 0 => by simp [total]
  | n + 1 => by
    simp only [total, total_shift g a n, Int.mul_add, Int.add_mul, Int.zero_add]; omega

theorem total_shift_zero (g : Int → Int) (a : Int) : ∀ n : Nat,
    total g a n = total (fun j => g (a + j)) 0 n
  | 0 => rfl
  | n + 1 => by simp only [total, total_shift_zero g a n, Int.zero_add]

/-- Sums over `K` blocks of `w` cells. -/
theorem total_blocks (f : Int → Int) (a : Int) (w : Nat) : ∀ K : Nat,
    total f a (w * K) = total (fun k => total f (a + w * k) w) 0 K
  | 0 => rfl
  | K + 1 => by
    rw [Nat.mul_succ, total_add, total_blocks f a w K]
    simp only [total, Int.zero_add, Int.natCast_mul]

/-- Two rows that agree outside a window have equal sums when they do on the window. -/
theorem total_window {f g : Int → Int} {t : Nat} (ht : 481 ≤ t)
    (ho : ∀ i, i < -198 ∨ 131 < i → f i = g i) (hw : total f (-198) 330 = total g (-198) 330) :
    total f (-(t + 1)) (2 * t + 3) = total g (-(t + 1)) (2 * t + 3) := by
  have e : 2 * t + 3 = (t - 197) + (330 + (t - 130)) := by omega
  have e1 : -((t : Int) + 1) + ((t - 197 : Nat) : Int) = -198 := by omega
  rw [e, total_add, total_add, total_add, total_add, e1, hw,
    total_congr (g := g) (t - 197) (fun j hj => ho _ (by omega)),
    total_congr (f := f) (g := g) (t - 130) (fun j hj => ho _ (by omega))]

/-! ### One strip -/

/-- Rule 30 at cell `j` of a strip with cells `X` and western neighbour `l`. -/
def nxt (l : Bool) (X j : Nat) : Bool :=
  rule (if j = 0 then l else X.testBit (j - 1)) (X.testBit j) (X.testBit (j + 1))

/-- A legal move of a strip of width `w` whose eastern cell stays black. The number of black cells
is right and the sum of their positions is too small by `d`. -/
def Fair (w : Nat) (l : Bool) (X Y : Nat) (d : Int) : Prop :=
  X.testBit (w - 1) = true ∧ Y.testBit (w - 1) = true ∧
  (∀ j, j < w → X.testBit j = false → Y.testBit j = nxt l X j) ∧
  ¬(l = true ∧ X.testBit 0 = true ∧ Y.testBit 0 = true) ∧
  (∀ j, j < w - 1 → ¬(X.testBit j = true ∧ X.testBit (j + 1) = true ∧
    Y.testBit j = true ∧ Y.testBit (j + 1) = true)) ∧
  total (fun j => ind (Y.testBit j.toNat)) 0 w = total (fun j => ind (nxt l X j.toNat)) 0 w ∧
  total (fun j => j * ind (Y.testBit j.toNat)) 0 w + d =
    total (fun j => j * ind (nxt l X j.toNat)) 0 w

instance (w : Nat) (l : Bool) (X Y : Nat) (d : Int) : Decidable (Fair w l X Y d) := by
  unfold Fair; infer_instance

/-- The row `x` shows the strip `X` on the `w` cells from `a` on. -/
def Shows (x : Int → Bool) (a : Int) (w X : Nat) : Prop := ∀ j : Nat, j < w → x (a + j) = X.testBit j

theorem evol_strip {x : Int → Bool} {a : Int} {w X : Nat} {l : Bool} (hx : Shows x a w X)
    (hl : x (a - 1) = l) (hb : X.testBit (w - 1) = true) (j : Nat) (hj : j < w) :
    evol x 1 (a + j) = nxt l X j := by
  show rule (x (a + j - 1)) (x (a + j)) (x (a + j + 1)) = _
  have h0 : x (a + j - 1) = if j = 0 then l else X.testBit (j - 1) := by
    by_cases h : j = 0
    · subst h; simpa using hl
    · rw [show a + (j : Int) - 1 = a + ((j - 1 : Nat) : Int) by omega, hx _ (by omega)]; simp [h]
  unfold nxt
  rw [h0, hx j hj]
  by_cases h : j = w - 1
  · subst h; rw [hb]; rfl
  · rw [show a + (j : Int) + 1 = a + ((j + 1 : Nat) : Int) by omega, hx _ (by omega)]

theorem strip_sums {x y : Int → Bool} {a : Int} {w X Y : Nat} {l : Bool} {d : Int}
    (hx : Shows x a w X) (hl : x (a - 1) = l) (hy : Shows y a w Y) (h : Fair w l X Y d) :
    total (fun i => ind (y i)) a w = total (fun i => ind (evol x 1 i)) a w ∧
    total (fun i => i * ind (y i)) a w + d = total (fun i => i * ind (evol x 1 i)) a w := by
  obtain ⟨hb, -, -, -, -, hc, hm⟩ := h
  have e1 : total (fun j => ind (y (a + j))) 0 w = total (fun j => ind (Y.testBit j.toNat)) 0 w :=
    total_congr w fun j hj => by simp [hy j hj]
  have e2 : total (fun j => ind (evol x 1 (a + j))) 0 w = total (fun j => ind (nxt l X j.toNat)) 0 w :=
    total_congr w fun j hj => by simp only [Int.zero_add, evol_strip hx hl hb j hj, Int.toNat_natCast]
  have e3 : total (fun j => j * ind (y (a + j))) 0 w = total (fun j => j * ind (Y.testBit j.toNat)) 0 w :=
    total_congr w fun j hj => by simp [hy j hj]
  have e4 : total (fun j => j * ind (evol x 1 (a + j))) 0 w =
      total (fun j => j * ind (nxt l X j.toNat)) 0 w :=
    total_congr w fun j hj => by simp only [Int.zero_add, evol_strip hx hl hb j hj, Int.toNat_natCast]
  have c : total (fun i => ind (y i)) a w = total (fun i => ind (evol x 1 i)) a w := by
    rw [total_shift_zero, total_shift_zero (fun i => ind (evol x 1 i)), e1, e2, hc]
  refine ⟨c, ?_⟩
  rw [total_shift, total_shift (fun i => ind (evol x 1 i)), c, e3, e4]; omega

/-! ### Fourteen strips side by side -/

/-- The row `e` outside `[-198, 131]`, a strip `p` of five cells at its western end, then thirteen
strips `S 0, …, S 12` of 25 cells. -/
def paint (e : Int → Bool) (p : Nat) (S : Nat → Nat) (i : Int) : Bool :=
  if i < -198 ∨ 131 < i then e i
  else if i < -193 then p.testBit (i + 198).toNat
  else (S ((i + 193).toNat / 25)).testBit ((i + 193).toNat % 25)

theorem paint_out (e : Int → Bool) (p : Nat) (S : Nat → Nat) {i : Int} (h : i < -198 ∨ 131 < i) :
    paint e p S i = e i := by simp [paint, h]

theorem paint_pin (e : Int → Bool) (p : Nat) (S : Nat → Nat) : Shows (paint e p S) (-198) 5 p := by
  intro j hj
  have h1 : ¬(-198 + (j : Int) < -198 ∨ 131 < -198 + (j : Int)) := by omega
  have h2 : -198 + (j : Int) < -193 := by omega
  have h3 : (-198 + (j : Int) + 198).toNat = j := by omega
  simp [paint, h1, h2, h3]

theorem paint_strip (e : Int → Bool) (p : Nat) (S : Nat → Nat) {k : Nat} (hk : k < 13) :
    Shows (paint e p S) (-193 + 25 * k) 25 (S k) := by
  intro j hj
  have h1 : ¬(-193 + 25 * (k : Int) + j < -198 ∨ 131 < -193 + 25 * (k : Int) + j) := by omega
  have h2 : ¬(-193 + 25 * (k : Int) + j < -193) := by omega
  have h3 : (-193 + 25 * (k : Int) + j + 193).toNat / 25 = k := by omega
  have h4 : (-193 + 25 * (k : Int) + j + 193).toNat % 25 = j := by omega
  simp [paint, h1, h2, h3, h4]

theorem locate {i : Int} (h : ¬(i < -198 ∨ 131 < i)) :
    (∃ j : Nat, j < 5 ∧ i = -198 + j) ∨ ∃ k j : Nat, k < 13 ∧ j < 25 ∧ i = -193 + 25 * k + j := by
  by_cases h1 : i < -193
  · exact .inl ⟨(i + 198).toNat, by omega, by omega⟩
  · exact .inr ⟨(i + 193).toNat / 25, (i + 193).toNat % 25, by omega, by omega, by omega⟩

/-- Fair strips make a claimed step, if what the first strip adds to the sum of the positions is
taken off by the others. -/
theorem passes_paint {t : Nat} (ht : 481 ≤ t) {e e' : Int → Bool} {p p' : Nat} {S S' : Nat → Nat}
    {D : Nat → Int} {d : Int} (hp : Fair 5 (e (-199)) p p' (-d))
    (hS : ∀ k, k < 13 → Fair 25 true (S k) (S' k) (D k)) (hD : total (fun k => D k.toNat) 0 13 = d)
    (he : ∀ i, i < -198 ∨ 131 < i → e' i = evol (paint e p S) 1 i) :
    Passes t (paint e p S) (paint e' p' S') := by
  have l0 : paint e p S (-198 - 1) = e (-199) := paint_out e p S (by omega)
  have lk : ∀ k : Nat, k < 13 → paint e p S (-193 + 25 * (k : Int) - 1) = true := by
    intro k hk
    by_cases h : k = 0
    · subst h
      have := paint_pin e p S 4 (by omega)
      rw [show -193 + 25 * ((0 : Nat) : Int) - 1 = -198 + ((4 : Nat) : Int) by omega, this]; exact hp.1
    · have := paint_strip e p S (k := k - 1) (by omega) 24 (by omega)
      rw [show -193 + 25 * (k : Int) - 1 = -193 + 25 * ((k - 1 : Nat) : Int) + ((24 : Nat) : Int) by omega,
        this]
      exact (hS _ (by omega)).1
  have out : ∀ i, i < -198 ∨ 131 < i → paint e' p' S' i = evol (paint e p S) 1 i := fun i h => by
    rw [paint_out e' p' S' h, he i h]
  have white : ∀ i, paint e p S i = false → paint e' p' S' i = evol (paint e p S) 1 i := by
    intro i hi
    by_cases h : i < -198 ∨ 131 < i
    · exact out i h
    rcases locate h with ⟨j, hj, rfl⟩ | ⟨k, j, hk, hj, rfl⟩
    · rw [paint_pin e' p' S' j hj, evol_strip (paint_pin e p S) l0 hp.1 j hj]
      exact hp.2.2.1 j hj (by rw [← paint_pin e p S j hj]; exact hi)
    · have f := hS k hk
      rw [paint_strip e' p' S' hk j hj, evol_strip (paint_strip e p S hk) (lk k hk) f.1 j hj]
      exact f.2.2.1 j hj (by rw [← paint_strip e p S hk j hj]; exact hi)
  -- a cell that follows Rule 30 dies next to a black western neighbour
  have dies : ∀ i, paint e p S i = true → paint e p S (i + 1) = true →
      evol (paint e p S) 1 (i + 1) = false := by
    intro i h1 h2
    show rule (paint e p S (i + 1 - 1)) (paint e p S (i + 1)) _ = false
    rw [show i + 1 - 1 = i by omega, h1, h2]; rfl
  have w330 : ∀ f : Int → Int, total f (-198) 330 =
      total f (-198) 5 + total (fun k => total f (-193 + 25 * k) 25) 0 13 := fun f => by
    rw [show 330 = 5 + 25 * 13 from rfl, total_add]
    exact congrArg _ (total_blocks f _ 25 13)
  have sp := strip_sums (paint_pin e p S) l0 (paint_pin e' p' S') hp
  have ss := fun k hk => strip_sums (paint_strip e p S hk) (lk k hk) (paint_strip e' p' S' hk) (hS k hk)
  refine ⟨white, ?_, out, ?_, ?_⟩
  · intro i ⟨h1, h2, h3, h4⟩
    by_cases h : i + 1 < -198 ∨ 131 < i + 1
    · have := dies i h1 h2
      rw [← out _ h, h4] at this; cases this
    rcases locate h with ⟨j, hj, e⟩ | ⟨k, j, hk, hj, e⟩
    · rw [e, paint_pin _ _ _ j hj] at h2 h4
      by_cases h0 : j = 0
      · subst h0
        rw [show i = -198 - 1 by omega, l0] at h1
        exact hp.2.2.2.1 ⟨h1, h2, h4⟩
      · rw [show i = -198 + ((j - 1 : Nat) : Int) by omega, paint_pin _ _ _ _ (by omega)] at h1 h3
        rw [show j = j - 1 + 1 by omega] at h2 h4
        exact hp.2.2.2.2.1 (j - 1) (by omega) ⟨h1, h2, h3, h4⟩
    · have f := hS k hk
      rw [e, paint_strip _ _ _ hk j hj] at h2 h4
      by_cases h0 : j = 0
      · subst h0; exact f.2.2.2.1 ⟨rfl, h2, h4⟩
      · rw [show i = -193 + 25 * (k : Int) + ((j - 1 : Nat) : Int) by omega,
          paint_strip _ _ _ hk _ (by omega)] at h1 h3
        rw [show j = j - 1 + 1 by omega] at h2 h4
        exact f.2.2.2.2.1 (j - 1) (by omega) ⟨h1, h2, h3, h4⟩
  · refine total_window ht (fun i h => by rw [out i h]) ?_
    rw [w330, w330, sp.1]
    exact congrArg _ (total_congr 13 fun k hk => by simpa using (ss k hk).1)
  · refine total_window ht (fun i h => by rw [out i h]) ?_
    rw [w330, w330]
    have : total (fun k => total (fun i => i * ind (paint e' p' S' i)) (-193 + 25 * k) 25) 0 13 +
        total (fun k => D k.toNat) 0 13 =
        total (fun k => total (fun i => i * ind (evol (paint e p S) 1 i)) (-193 + 25 * k) 25) 0 13 := by
      rw [← total_plus]
      exact total_congr 13 fun k hk => by simpa using (ss k hk).2
    have := sp.2
    omega

/-! ### The moves -/

/-- The five western cells after a step, for each colour of the cell outside. They stay in seven
states, the eastern cell stays black, and the number of black cells is right. -/
def pinNext : Nat → Bool → Nat
  | 16, false => 24 | 16, true => 25 | 20, false => 22 | 20, true => 23 | 21, false => 21
  | 21, true => 20 | 22, false => 21 | 22, true => 20 | 23, false => 20 | 23, true => 16
  | 24, false => 20 | 24, true => 21 | 25, false => 23 | _, _ => 22

/-- By how much the sum of the positions is then too large. -/
def pinOff : Nat → Bool → Nat
  | 22, _ => 1 | 23, false => 2 | 24, _ => 1 | 25, _ => 1 | _, _ => 0

def pins : List Nat := [16, 20, 21, 22, 23, 24, 25]

theorem pin_fair : ∀ p ∈ pins, ∀ a, Fair 5 a p (pinNext p a) (-(pinOff p a : Int)) ∧
    pinNext p a ∈ pins ∧ pinOff p a < 3 := by decide +kernel

/-- Three loops of nine ticks from one state. The first move takes `d = 0, 1, 2` off the sum of the
positions, the others are exact. -/
def serve (d ph : Nat) : Nat :=
  (([[31992062, 21259540, 24034743, 17469584, 26933753, 23219846, 20443850, 29642362, 19839890],
    [31992062, 21259538, 24034750, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050],
    [31992062, 21253396, 24049079, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050]
    ] : List (List Nat)).getD d []).getD ph 0

theorem serve_first : ∀ d < 3, ∀ d' < 3, Fair 25 true (serve d 0) (serve d' 1) d' := by decide +kernel

theorem serve_rest : ∀ d < 3, ∀ ph < 9, ph ≠ 0 →
    Fair 25 true (serve d ph) (serve d ((ph + 1) % 9)) 0 := by decide +kernel

/-- Position `j` of block `k` for a strip that stays: two states whose cell `18` is white. -/
def stay (j : Nat) : Nat := if j % 2 = 0 then 30100444 else 20593235

/-- Position `j` of block `k`, of length `16 + 2 k`, for a strip that visits two states whose cell
`18` is black, stays there for `2 k` ticks and returns. -/
def visit (k j : Nat) : Nat :=
  if j < 9 then ([30100444, 24262983, 21980972, 24197607, 19654172, 31603507, 18303438, 27623218,
    18688462] : List Nat).getD j 0
  else if j < 9 + 2 * k then if j % 2 = 1 then 27651698 else 18688462
  else ([27651698, 20466652, 31781447, 22748652, 21148963, 23500276, 20771111, 30100444] :
    List Nat).getD (j - (9 + 2 * k)) 0

def tile (c : Bool) (k j : Nat) : Nat := if c then visit k j else stay j

theorem stay_fair (j : Nat) : Fair 25 true (stay j) (stay (j + 1)) 0 := by
  have h : Fair 25 true 30100444 20593235 0 ∧ Fair 25 true 20593235 30100444 0 := by decide +kernel
  unfold stay
  rcases (by omega : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0) with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [a, b, h]

theorem visit_fair (k j : Nat) (hj : j < 16 + 2 * k) : Fair 25 true (visit k j) (visit k (j + 1)) 0 := by
  have go : ∀ i < 8, Fair 25 true (visit 0 i) (visit 0 (i + 1)) 0 := by decide +kernel
  have back : ∀ i < 7, Fair 25 true (visit 0 (9 + i)) (visit 0 (9 + (i + 1))) 0 := by decide +kernel
  have mid : Fair 25 true 18688462 27651698 0 ∧ Fair 25 true 27651698 18688462 0 := by decide +kernel
  by_cases h1 : j < 8
  · have := go j h1
    simpa [visit, h1, show j < 9 by omega, show j + 1 < 9 by omega] using this
  by_cases h2 : 9 + 2 * k ≤ j
  · obtain ⟨i, rfl⟩ : ∃ i, j = 9 + 2 * k + i := ⟨j - (9 + 2 * k), by omega⟩
    have := back i (by omega)
    simpa [visit, show ¬(9 + 2 * k + i < 9) by omega, show ¬(9 + 2 * k + i + 1 < 9) by omega,
      show ¬(9 + i < 9) by omega, show 9 + 2 * k + i + 1 - (9 + 2 * k) = i + 1 by omega,
      show ¬(9 + 2 * k + i + 1 < 9 + 2 * k) by omega, show ¬(9 + 2 * k + i < 9 + 2 * k) by omega,
      show ¬(9 + (i + 1) < 9) by omega] using this
  -- the two black states alternate, on odd and even positions
  have b : ∀ i, 8 ≤ i → i ≤ 9 + 2 * k → visit k i = if i % 2 = 1 then 27651698 else 18688462 := by
    intro i h3 h4
    by_cases h5 : i = 8
    · subst h5; rfl
    by_cases h6 : i = 9 + 2 * k
    · subst h6
      simp [visit, show ¬(9 + 2 * k < 9) by omega, show (9 + 2 * k) % 2 = 1 by omega]
    · simp [visit, show ¬(i < 9) by omega, show i < 9 + 2 * k by omega]
  rw [b j (by omega) (by omega), b (j + 1) (by omega) (by omega)]
  rcases (by omega : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0) with ⟨u, v⟩ | ⟨u, v⟩ <;>
    simp [u, v, mid]

theorem tile_fair (c : Bool) (k j : Nat) (hj : j < 16 + 2 * k) :
    Fair 25 true (tile c k j) (tile c k (j + 1)) 0 := by
  cases c
  · exact stay_fair j
  · exact visit_fair k j hj

theorem tile_start (c : Bool) (k : Nat) : tile c k 0 = 30100444 := by cases c <;> rfl

theorem tile_end (c : Bool) (k : Nat) : tile c k (16 + 2 * k) = 30100444 := by
  cases c
  · simp [tile, stay, show (16 + 2 * k) % 2 = 0 by omega]
  · simp [tile, visit, show ¬(16 + 2 * k < 9) by omega, show ¬(16 + 2 * k < 9 + 2 * k) by omega,
      show 16 + 2 * k - (9 + 2 * k) = 7 by omega]

/-! ### The schedule -/

/-- The block and the position in it, `u` ticks after the first block starts. -/
def pos : Nat → Nat × Nat
  | 0 => (0, 0)
  | u + 1 => if (pos u).2 + 1 = 16 + 2 * (pos u).1 then ((pos u).1 + 1, 0) else ((pos u).1, (pos u).2 + 1)

theorem pos_lt : ∀ u, (pos u).2 < 16 + 2 * (pos u).1
  | 0 => by decide
  | u + 1 => by
    have := pos_lt u
    simp only [pos]; split <;> simp <;> omega

/-- The strip at tick `u` that visits in block `k` when `b k` holds. -/
def path (b : Nat → Bool) (u : Nat) : Nat := tile (b (pos u).1) (pos u).1 (pos u).2

theorem path_succ (b : Nat → Bool) (u : Nat) :
    path b (u + 1) = tile (b (pos u).1) (pos u).1 ((pos u).2 + 1) := by
  unfold path
  simp only [pos]
  split
  · next h => rw [h, tile_end]; exact tile_start _ _
  · rfl

/-- The strips `0..5, 10, 11, 12` take turns, strips `7, 8` follow `A` and strips `6, 9` follow `B`. -/
def job (k : Nat) : Nat := if k < 6 then k else k - 4

def strips (m : Nat → Nat) (u A B k : Nat) : Nat :=
  if k = 7 ∨ k = 8 then A else if k = 6 ∨ k = 9 then B else serve (m (job k)) ((u + 9 - job k) % 9)

/-- What strip `k` takes off the sum of the positions at tick `u`. -/
def share (u d k : Nat) : Int :=
  if k = 7 ∨ k = 8 then 0 else if k = 6 ∨ k = 9 then 0 else if job k = u % 9 then d else 0

theorem share_total (u d : Nat) : total (fun k => share u d k.toNat) 0 13 = d := by
  rcases (by omega : u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨
    u % 9 = 6 ∨ u % 9 = 7 ∨ u % 9 = 8) with h | h | h | h | h | h | h | h | h <;>
  simp [total, share, job, h]

theorem strips_fair {m : Nat → Nat} (hm : ∀ j, m j < 3) {u d A A' B B' : Nat} (hd : d < 3)
    (hA : Fair 25 true A A' 0) (hB : Fair 25 true B B' 0) (k : Nat) (hk : k < 13) :
    Fair 25 true (strips m u A B k) (strips (fun j => if j = u % 9 then d else m j) (u + 1) A' B' k)
      (share u d k) := by
  unfold strips share
  by_cases h1 : k = 7 ∨ k = 8
  · simpa [h1] using hA
  by_cases h2 : k = 6 ∨ k = 9
  · simpa [h1, h2] using hB
  have hj : job k < 9 := by unfold job; split <;> omega
  simp only [h1, h2, ite_false]
  by_cases h3 : job k = u % 9
  · rw [ite_eq_left h3, ite_eq_left h3, show (u + 9 - job k) % 9 = 0 by omega,
      show (u + 1 + 9 - job k) % 9 = 1 by omega]
    exact serve_first _ (hm _) _ hd
  · rw [ite_eq_right h3, ite_eq_right h3, show (u + 1 + 9 - job k) % 9 = ((u + 9 - job k) % 9 + 1) % 9 by omega]
    exact serve_rest _ (hm _) _ (by omega) (by omega)

/-! ### The start: 481 genuine ticks and 27 more -/

/-- The row at tick `t` whose cell `i` is bit `i + t` of `m`. -/
def bits (m t : Nat) (i : Int) : Bool := if i < -(t : Int) then false else m.testBit (i + t).toNat

/-- Rule 30 on such numbers. -/
def up (m : Nat) : Nat := (m <<< 2) ^^^ ((m <<< 1) ||| m)

theorem evol_bits (m t : Nat) (i : Int) : evol (bits m t) 1 i = bits (up m) (t + 1) i := by
  show rule (bits m t (i - 1)) (bits m t i) (bits m t (i + 1)) = _
  by_cases h : i < -((t + 1 : Nat) : Int)
  · simp [bits, rule, show i - 1 < -(t : Int) by omega, show i < -(t : Int) by omega,
      show i + 1 < -(t : Int) by omega, show i < -((t : Int) + 1) by omega]
  obtain ⟨n, hn⟩ : ∃ n : Nat, i + (t + 1 : Nat) = n := ⟨(i + (t + 1 : Nat)).toNat, by omega⟩
  have e : bits (up m) (t + 1) i = (up m).testBit n := by
    simp only [bits, h, ite_false]; rw [show (i + ((t + 1 : Nat) : Int)).toNat = n by omega]
  have b : ∀ q : Nat, ∀ p : Int, p + t + q = n → bits m t p = (decide (q ≤ n) && m.testBit (n - q)) := by
    intro q p hp
    unfold bits
    by_cases h1 : p < -(t : Int)
    · simp [h1, show ¬ q ≤ n by omega]
    · simp [h1, show q ≤ n by omega, show (p + t).toNat = n - q by omega]
  rw [e, b 2 (i - 1) (by omega), b 1 i (by omega), b 0 (i + 1) (by omega)]
  simp [up, rule, Nat.testBit_shiftLeft]

/-- The true row at tick `t` as a number. -/
def seedBits : Nat → Nat
  | 0 => 1
  | t + 1 => up (seedBits t)

theorem cell_bits : ∀ (t : Nat) (i : Int), cell t i = bits (seedBits t) t i
  | 0, i => by
    by_cases h : i < 0
    · simp [cell, bits, h]; omega
    · by_cases h0 : i = 0
      · subst h0; rfl
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n + 1 : Nat) := ⟨(i - 1).toNat, by omega⟩
        simp [cell, bits, seedBits, show ¬((n : Int) + 1 < 0) by omega, Nat.testBit_succ]; omega
  | t + 1, i => by
    rw [seedBits, ← evol_bits]
    show rule (cell t (i - 1)) (cell t i) (cell t (i + 1)) =
      rule (bits (seedBits t) t (i - 1)) (bits (seedBits t) t i) (bits (seedBits t) t (i + 1))
    rw [cell_bits t, cell_bits t, cell_bits t]

/-- The cells `-198, …, 131` at ticks `482, …, 508`, the western cell in the lowest bit. -/
def entry : List Nat := [
    0x2b1cc4528b614996d285ec63eaaa5b05627a42959f674c75b36dc2f4537d128d3e8ecc74e94b692f059,
    0x29a76eded9337ef25ecca2952aabc98d378be6e5751c76949d28a496dd05bed8e8d276c3af7a2fca8d7,
    0x2e9d48504fdc281f9277b6f5eaa27f59c4d85c9c55a6d467f5edbff25488948d2d5f94648a0b453ad90,
    0x22e57cd8b90a6c20ff9404548a97a9472f4c97e6d4ba569c8420845f97ddf7d9e51176bfdb1a6cea979,
    0x369c27952f9bca5128e60ed7daf50e6de53b749a572bd2e7ce71ce8a7081108e9dba54088ab3a72af17,
    0x22ea5d75c8e93bdbed3d14428a1593a51ce917ebd1e85cb933aa78d9d9c3b9da612bd61dda9e3ce29b0,
    0x364bc8553d4ee85084e5b6e6db34fcbdb70eb2a04b2cc72fed29cd969724874bd3e29528926b4736e99,
    0x25f27cd1e5788cd9cf3d20ba4ad32ba105949eb0f9e769c489ee74f2f5df4d788e96f5edffaa2dd48f6,
    0x394dcb9a9c4ddb4f30e5f18bfa9ee2b38cf7e289a65c4f2fd729972c5142790dd2f2140815236457d14,
    0x2e743af2eaf14a3ae93d0a594274969d539096debbc6f1c494ef65eadb678f985caf361c35f65ec29b6,
    0x23c6489caa4b7b624ee59bcf6797f2e55cf9f284286a5a2f77a458aa511cd26cd385e52a605394a6e94,
    0x346bfdf3abf84a37ba9c71791a701cbd170e4ece6cabd348543ecdabdba75fab5e48bdebb0dee79caf6,
    0x26c2041d0a44fb4528769a57b3982785a595f4b9a7a15d7cd66430aa911d122a4bb5a42899423973854,
    0x3a670e349beb496dec94f3c49e745ccd3cf127971d33444b93be59aafba5bf6bf2a53e6def674e5e4d7,
    0x29d89b53eaa93f4147f72d2f739697b9cb4bdce5a5ee6ef2fca58e2a909d290a1c9de5c0a23a758bf94,
    0x2755f25e828fea2328a4e8e94e7474a73a3a539d1d29c08ea73cd36af9e5ef9b33745c61b74b9552177,
    0x3d051fd444d14b75edbf2d2f739697b9cb4bdce5a5ee61d2b9e39d42571908e9ee1696b2917a755f254,
    0x288ca296ef5b78548484e8e94e7474a73a3a539d1d29d34e2734e567d1af9d2e2332f4aefa4bd051fd7,
    0x2dd7b6f0a2510cd7cfcf2d2f739697b9cb4bdce5a5ee5e795de7b85a5a8a65e975dc97a0a3fa88ca290,
    0x21521219b7db9b127434e8e94e7474a73a3a539d1d29d1c708b88ccbd2dbd92f4147f5119452dd7b6f9,
    0x335f3f370288e9bf96572d2f739697b9cb4bdce5a5ee5a699da5d7725e828fea232895baf6de1521216,
    0x2c49d0d186dd2e2273d4e8e94e7474a73a3a539d1d29cbaee4bd051fd446512b75edf42a424335f3f34,
    0x26fe595aca45e975dc972d2f739697b9cb4bdce5a5ee7a0a3fa88ca296ebdbe85128866be7e6c49d0d7,
    0x3889cf52bbe92f4147f4e8e94e7474a73a3a539d1d29d119452dd7b6f0a2510cdbedcd893a1a6fe5950,
    0x25d7725e828fea2328a72d2f739697b9cb4bdce5a5ee5baf6de1521219b7db9b814474dfcb2b889cf59,
    0x3d051fd446512b75edbce8e94e7474a73a3a539d1d29c2a424335f3f370288e8c36e971139ea5d77257,
    0x2889a296ebdbe85484872d2f739697b9cb4bdce5a5ee66be7e6c49d0d186dd2d6522f4baee4bd051fd4]

/-- The claimed rows at ticks `481, …, 508`: those cells, and Rule 30 elsewhere. -/
def begin : Nat → Nat
  | 0 => seedBits 481
  | s + 1 => up (begin s) ^^^
      ((((up (begin s) >>> (s + 284)) % 2 ^ 330) ^^^ entry.getD s 0) <<< (s + 284))

/-- The `w` ones from bit `s` on. -/
def ones (w s : Nat) : Nat := (2 ^ w - 1) <<< s

/-- What is checked at each of the 27 steps: errors only at old black cells of `[-198, 131]`, no two
adjacent survivors, and the two sums over that interval. -/
def Good (s : Nat) : Prop :=
  let x := begin s; let y := begin (s + 1); let e := y ^^^ up x; let k := y &&& (x <<< 1)
  e &&& ((x <<< 1) &&& ones 330 (s + 284)) = e ∧ k &&& (k <<< 1) = 0 ∧
  total (fun i => ind (bits y (482 + s) i)) (-198) 330 =
    total (fun i => ind (bits (up x) (482 + s) i)) (-198) 330 ∧
  total (fun i => i * ind (bits y (482 + s) i)) (-198) 330 =
    total (fun i => i * ind (bits (up x) (482 + s) i)) (-198) 330

instance (s : Nat) : Decidable (Good s) := by unfold Good; infer_instance

theorem all_good : ∀ s < 27, Good s := by decide +kernel

theorem bits_out {m t : Nat} {i : Int} (h : i < -(t : Int)) : bits m t i = false := by
  simp only [bits, h, ite_true]

/-- A bit of `e` lies over a bit of `x` and in the mask. -/
theorem masked {e x n w s : Nat} (h : e &&& ((x <<< 1) &&& ones w s) = e)
    (hn : e.testBit n = true) : x.testBit (n - 1) = true ∧ 1 ≤ n ∧ s ≤ n ∧ n < s + w := by
  have hb := congrArg (Nat.testBit · n) h
  simp only [ones, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hn, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.2, hb.1.1, hb.2.1, by omega⟩

theorem passes_begin (s : Nat) (hs : s < 27) :
    Passes (481 + s) (bits (begin s) (481 + s)) (bits (begin (s + 1)) (482 + s)) := by
  obtain ⟨he, hk, hc, hm⟩ := all_good s hs
  have ev : ∀ i, evol (bits (begin s) (481 + s)) 1 i = bits (up (begin s)) (482 + s) i := fun i => by
    rw [evol_bits, show 481 + s + 1 = 482 + s by omega]
  -- a wrong cell was black and lies in the interval
  have err : ∀ i, bits (begin (s + 1)) (482 + s) i ≠ bits (up (begin s)) (482 + s) i →
      bits (begin s) (481 + s) i = true ∧ -198 ≤ i ∧ i ≤ 131 := by
    intro i h
    by_cases h0 : i < -((482 + s : Nat) : Int)
    · exact absurd ((bits_out h0).trans (bits_out h0).symm) h
    obtain ⟨n, hn⟩ : ∃ n : Nat, i + (482 + s : Nat) = n := ⟨(i + (482 + s : Nat)).toNat, by omega⟩
    simp only [bits, h0, ite_false, show (i + ((482 + s : Nat) : Int)).toNat = n by omega] at h
    have hx : (begin (s + 1) ^^^ up (begin s)).testBit n = true := by
      rw [Nat.testBit_xor]
      cases h1 : (begin (s + 1)).testBit n <;> cases h2 : (up (begin s)).testBit n <;> simp_all
    obtain ⟨m1, m2, m3, m4⟩ := masked he hx
    refine ⟨?_, by omega, by omega⟩
    simp only [bits, show ¬ i < -((481 + s : Nat) : Int) by omega, ite_false,
      show (i + ((481 + s : Nat) : Int)).toNat = n - 1 by omega]
    exact m1
  have white : ∀ i, bits (begin s) (481 + s) i = false → bits (begin (s + 1)) (482 + s) i =
      evol (bits (begin s) (481 + s)) 1 i := fun i h => by
    rw [ev]; exact Decidable.byContradiction fun n => by rw [(err i n).1] at h; cases h
  have out : ∀ i, i < -198 ∨ 131 < i → bits (begin (s + 1)) (482 + s) i =
      evol (bits (begin s) (481 + s)) 1 i := fun i h => by
    rw [ev]; exact Decidable.byContradiction fun n => by have := (err i n).2; omega
  refine ⟨white, ?_, out, ?_, ?_⟩
  · intro i ⟨h1, h2, h3, h4⟩
    have g : ¬ i < -((481 + s : Nat) : Int) := fun h => by rw [bits_out h] at h1; cases h1
    obtain ⟨n, hn⟩ : ∃ n : Nat, i + (481 + s : Nat) = n := ⟨(i + (481 + s : Nat)).toNat, by omega⟩
    simp only [bits, g, ite_false, show ¬ i + 1 < -((481 + s : Nat) : Int) by omega,
      show ¬ i < -((482 + s : Nat) : Int) by omega, show ¬ i + 1 < -((482 + s : Nat) : Int) by omega,
      show (i + ((481 + s : Nat) : Int)).toNat = n by omega,
      show (i + 1 + ((481 + s : Nat) : Int)).toNat = n + 1 by omega,
      show (i + ((482 + s : Nat) : Int)).toNat = n + 1 by omega,
      show (i + 1 + ((482 + s : Nat) : Int)).toNat = n + 2 by omega] at h1 h2 h3 h4
    have := congrArg (Nat.testBit · (n + 2)) hk
    simp [Nat.testBit_shiftLeft, h1, h2, h3, h4] at this
  · refine total_window (by omega) (fun i h => by rw [out i h]) ?_
    simp only [ev]; exact hc
  · refine total_window (by omega) (fun i h => by rw [out i h]) ?_
    simp only [ev]; exact hm

/-! ### The histories -/

/-- What all the histories share: the row outside, the western strip, and the loops in use. -/
structure Core where
  ext : Int → Bool
  pin : Nat
  mem : Nat → Nat

def core : Nat → Core
  | 0 => ⟨bits (begin 27) 508, 20, fun j => if j = 2 ∨ j = 3 ∨ j = 7 then 1 else if j = 8 then 2 else 0⟩
  | u + 1 =>
    let c := core u
    ⟨evol (paint c.ext c.pin (strips c.mem u 30100444 30100444)) 1, pinNext c.pin (c.ext (-199)),
      fun j => if j = u % 9 then pinOff c.pin (c.ext (-199)) else c.mem j⟩

theorem core_ok : ∀ u, (core u).pin ∈ pins ∧ ∀ j, (core u).mem j < 3
  | 0 => ⟨by decide, fun j => by
      show (if j = 2 ∨ j = 3 ∨ j = 7 then 1 else if j = 8 then 2 else 0) < 3
      split
      · decide
      · split <;> decide⟩
  | u + 1 => by
    obtain ⟨h1, h2⟩ := core_ok u
    have := pin_fair _ h1 ((core u).ext (-199))
    refine ⟨this.2.1, fun j => ?_⟩
    show (if j = u % 9 then _ else (core u).mem j) < 3
    split
    · exact this.2.2
    · exact h2 j

/-- The row `u` ticks after 508, for the choices `b`. -/
def late (b : Nat → Bool) (u : Nat) : Int → Bool :=
  paint (core u).ext (core u).pin (strips (core u).mem u (path b u) (path (fun k => !b k) u))

theorem path_fair (b : Nat → Bool) (u : Nat) : Fair 25 true (path b u) (path b (u + 1)) 0 := by
  rw [path_succ]; exact tile_fair _ _ _ (pos_lt u)

theorem late_passes (b : Nat → Bool) (u : Nat) : Passes (508 + u) (late b u) (late b (u + 1)) := by
  obtain ⟨h1, h2⟩ := core_ok u
  have hp := pin_fair _ h1 ((core u).ext (-199))
  refine passes_paint (by omega) hp.1 (strips_fair h2 hp.2.2 (path_fair b u) (path_fair _ u))
    (share_total u _) fun i hi => ?_
  -- cells outside do not see the tiles
  have near : ∀ j, j ≤ -198 ∨ 131 ≤ j → paint (core u).ext (core u).pin
      (strips (core u).mem u 30100444 30100444) j = late b u j := by
    intro j hj
    by_cases o : j < -198 ∨ 131 < j
    · rw [late, paint_out _ _ _ o, paint_out _ _ _ o]
    rcases (by omega : j = -198 ∨ j = 131) with rfl | rfl <;> rfl
  show rule _ _ _ = rule _ _ _
  simp only [evol]
  rw [near _ (by omega), near _ (by omega), near _ (by omega)]; rfl

theorem late_zero (b : Nat → Bool) : late b 0 = bits (begin 27) 508 := by
  funext i
  by_cases h : i < -198 ∨ 131 < i
  · exact paint_out _ _ _ h
  have key : ∀ n < 330, paint (fun _ => false) 20 (strips (core 0).mem 0 30100444 30100444)
      (-198 + (n : Nat)) = bits (begin 27) 508 (-198 + (n : Nat)) := by decide +kernel
  have := key (i + 198).toNat (by omega)
  rw [show -198 + (((i + 198).toNat : Nat) : Int) = i by omega] at this
  rw [← this]
  have e : ∀ c : Nat → Bool, path c 0 = 30100444 := fun c => tile_start _ _
  simp only [late, e, paint, h, ite_false]; rfl

/-- The claimed history for the choices `b`. -/
def history (b : Nat → Bool) (t : Nat) : Int → Bool :=
  if t ≤ 481 then cell t else if t < 508 then bits (begin (t - 481)) t else late b (t - 508)

theorem passes_true (t : Nat) (x : Int → Bool) : Passes t x (evol x 1) where
  white _ _ := rfl
  apart i := by
    rintro ⟨h1, h2, -, h4⟩
    have : evol x 1 (i + 1) = rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) := rfl
    rw [this, show i + 1 - 1 = i by omega, h1, h2] at h4; cases h4
  outside _ _ := rfl
  count := rfl
  sum := rfl

theorem history_passes (b : Nat → Bool) (t : Nat) : Passes t (history b t) (history b (t + 1)) := by
  by_cases h1 : t < 481
  · have : history b (t + 1) = evol (history b t) 1 := by
      simp only [history, show t ≤ 481 by omega, show t + 1 ≤ 481 by omega, ite_true]; rfl
    rw [this]; exact passes_true _ _
  by_cases h2 : t < 508
  · obtain ⟨s, rfl⟩ : ∃ s, t = 481 + s := ⟨t - 481, by omega⟩
    have a : history b (481 + s) = bits (begin s) (481 + s) := by
      by_cases h : s = 0
      · subst h; funext i; exact cell_bits 481 i
      · simp only [history, show ¬ 481 + s ≤ 481 by omega, h2, ite_true, ite_false,
          show 481 + s - 481 = s by omega]
    have c : history b (481 + s + 1) = bits (begin (s + 1)) (482 + s) := by
      by_cases h : s = 26
      · subst h; exact late_zero b
      · rw [show 481 + s + 1 = 482 + s by omega]
        simp only [history, show ¬ 482 + s ≤ 481 by omega, show 482 + s < 508 by omega,
          ite_true, ite_false, show 482 + s - 481 = s + 1 by omega]
    rw [a, c]; exact passes_begin s (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, t = 508 + u := ⟨t - 508, by omega⟩
    have a : ∀ v, history b (508 + v) = late b v := fun v => by
      simp only [history, show ¬ 508 + v ≤ 481 by omega, show ¬ 508 + v < 508 by omega, ite_false,
        show 508 + v - 508 = v by omega]
    rw [a, show 508 + u + 1 = 508 + (u + 1) by omega, a]; exact late_passes b u

theorem history_white (b : Nat → Bool) : ∀ (t : Nat) (i : Int), i < -(t : Int) ∨ (t : Int) < i →
    history b t i = false
  | 0, i, h => by show decide (i = 0) = false; simp; omega
  | t + 1, i, h => by
    have e : history b (t + 1) i = evol (history b t) 1 i := by
      by_cases h1 : t < 481
      · simp only [history, show t ≤ 481 by omega, show t + 1 ≤ 481 by omega, ite_true]; rfl
      · exact (history_passes b t).outside i (by omega)
    rw [e]
    show rule (history b t (i - 1)) (history b t i) (history b t (i + 1)) = false
    rw [history_white b t _ (by omega), history_white b t _ (by omega), history_white b t _ (by omega)]
    rfl

/-! ### One record -/

/-- The part of a record that one strip gives, with positions from its western end. -/
def share1 (p q : Bool) (X Y : Nat) : Int :=
  total (fun j => ind (X.testBit j.toNat == p && Y.testBit j.toNat == q)) 0 25

def share2 (p q : Bool) (X Y : Nat) : Int :=
  total (fun j => j * ind (X.testBit j.toNat == p && Y.testBit j.toNat == q)) 0 25

theorem strip_record (p q : Bool) {x y : Int → Bool} {a : Int} {X Y : Nat} (hx : Shows x a 25 X)
    (hy : Shows y a 25 Y) :
    total (fun i => ind (x i == p && y i == q)) a 25 = share1 p q X Y ∧
    total (fun i => i * ind (x i == p && y i == q)) a 25 = a * share1 p q X Y + share2 p q X Y := by
  have e1 : total (fun i => ind (x i == p && y i == q)) a 25 = share1 p q X Y := by
    rw [total_shift_zero]; exact total_congr 25 fun j hj => by simp [hx j hj, hy j hj]
  refine ⟨e1, ?_⟩
  rw [total_shift, e1]
  exact congrArg _ (total_congr 25 fun j hj => by simp [hx j hj, hy j hj])

/-- Exchanging the strips `7, 8` with the strips `6, 9` does not change the record: the two pairs
have the same sum of origins. -/
theorem record_swap {t : Nat} (ht : 481 ≤ t) (p q : Bool) (e e' : Int → Bool) (c c' : Nat)
    (m m' : Nat → Nat) (u u' A A' B B' : Nat) :
    record t (paint e c (strips m u A B)) (paint e' c' (strips m' u' A' B')) p q =
    record t (paint e c (strips m u B A)) (paint e' c' (strips m' u' B' A')) p q := by
  have w330 : ∀ f : Int → Int, total f (-198) 330 =
      total f (-198) 5 + total (fun k => total f (-193 + 25 * k) 25) 0 13 := fun f => by
    rw [show 330 = 5 + 25 * 13 from rfl, total_add]
    exact congrArg _ (total_blocks f _ 25 13)
  have blocks : ∀ S S' : Nat → Nat,
      total (fun k => total (fun i => ind (paint e c S i == p && paint e' c' S' i == q))
        (-193 + 25 * k) 25) 0 13 = total (fun k => share1 p q (S k.toNat) (S' k.toNat)) 0 13 ∧
      total (fun k => total (fun i => i * ind (paint e c S i == p && paint e' c' S' i == q))
        (-193 + 25 * k) 25) 0 13 = total (fun k => (-193 + 25 * k) * share1 p q (S k.toNat) (S' k.toNat) +
          share2 p q (S k.toNat) (S' k.toNat)) 0 13 := fun S S' =>
    ⟨total_congr 13 fun k hk => by
      simpa using (strip_record p q (paint_strip e c S hk) (paint_strip e' c' S' hk)).1,
     total_congr 13 fun k hk => by
      simpa using (strip_record p q (paint_strip e c S hk) (paint_strip e' c' S' hk)).2⟩
  have west : ∀ S S' T T' : Nat → Nat, ∀ i, i < -193 ∨ 131 < i →
      ind (paint e c S i == p && paint e' c' S' i == q) =
      ind (paint e c T i == p && paint e' c' T' i == q) := by
    intro S S' T T' i h
    by_cases o : i < -198 ∨ 131 < i
    · simp only [paint, o, ite_true]
    · simp only [paint, o, show i < -193 by omega, ite_true, ite_false]
  have w1 : total (fun i => ind (paint e c (strips m u A B) i == p &&
      paint e' c' (strips m' u' A' B') i == q)) (-198) 5 = total (fun i => ind
      (paint e c (strips m u B A) i == p && paint e' c' (strips m' u' B' A') i == q)) (-198) 5 :=
    total_congr 5 fun j hj => west _ _ _ _ _ (by omega)
  have w2 : total (fun i => i * ind (paint e c (strips m u A B) i == p &&
      paint e' c' (strips m' u' A' B') i == q)) (-198) 5 = total (fun i => i * ind
      (paint e c (strips m u B A) i == p && paint e' c' (strips m' u' B' A') i == q)) (-198) 5 :=
    total_congr 5 fun j hj => congrArg _ (west _ _ _ _ _ (by omega))
  refine Prod.ext (total_window ht (fun i h => west _ _ _ _ i (by omega)) ?_)
    (total_window ht (fun i h => congrArg (i * ·) (west _ _ _ _ i (by omega))) ?_)
  · rw [w330, w330, (blocks _ _).1, (blocks _ _).1, w1]
    simp [total, strips]; omega
  · rw [w330, w330, (blocks _ _).2, (blocks _ _).2, w2]
    simp [total, strips]; omega

theorem late_record (b : Nat → Bool) (u : Nat) (p q : Bool) :
    record (508 + u) (late b u) (late b (u + 1)) p q =
    record (508 + u) (late (fun _ => true) u) (late (fun _ => true) (u + 1)) p q := by
  unfold late
  simp only [path_succ]
  simp only [path]
  cases b (pos u).1
  · exact record_swap (by omega) p q _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

theorem history_record (b : Nat → Bool) (t : Nat) (p q : Bool) :
    record t (history b t) (history b (t + 1)) p q =
    record t (history (fun _ => true) t) (history (fun _ => true) (t + 1)) p q := by
  have same : ∀ s, s ≤ 508 → history b s = history (fun _ => true) s := by
    intro s hs
    by_cases h : s = 508
    · subst h; exact (late_zero b).trans (late_zero _).symm
    · unfold history; split
      · rfl
      · simp [show s < 508 by omega]
  by_cases h : t < 508
  · rw [same t (by omega), same (t + 1) (by omega)]
  · obtain ⟨u, rfl⟩ : ∃ u, t = 508 + u := ⟨t - 508, by omega⟩
    have a : ∀ c v, history c (508 + v) = late c v := fun c v => by
      simp only [history, show ¬ 508 + v ≤ 481 by omega, show ¬ 508 + v < 508 by omega, ite_false,
        show 508 + v - 508 = v by omega]
    rw [a, a, show 508 + u + 1 = 508 + (u + 1) by omega, a, a]; exact late_record b u p q

/-! ### The centre -/

/-- The colours of a visiting block of length `16 + 2 k`, of which `8 + 2 k` are black. -/
def word (k j : Nat) : Bool :=
  j == 2 || (decide (6 ≤ j) && decide (j ≤ 9 + 2 * k)) || j == 11 + 2 * k || decide (14 + 2 * k ≤ j)

theorem tile_centre (c : Bool) (k j : Nat) (hj : j < 16 + 2 * k) :
    (tile c k j).testBit 18 = (c && word k j) := by
  cases c
  · rw [Bool.false_and]; unfold tile stay; simp only [Bool.false_eq_true, ite_false]; split <;> decide
  show (visit k j).testBit 18 = _
  by_cases h1 : j < 9
  · have := (by decide : ∀ i < 9, (visit 0 i).testBit 18 = (i == 2 || decide (6 ≤ i))) j h1
    simp only [visit, h1, ite_true] at this ⊢
    rw [this]; simp only [word, Bool.true_and, show j ≤ 9 + 2 * k by omega,
      show ¬ 14 + 2 * k ≤ j by omega, show (j == 11 + 2 * k) = false by simp; omega]; simp
  by_cases h2 : j < 9 + 2 * k
  · have : word k j = true := by simp [word, show 6 ≤ j by omega, show j ≤ 9 + 2 * k by omega]
    rw [this]; simp only [visit, h1, h2, ite_true, ite_false]; split <;> decide
  · obtain ⟨i, rfl⟩ : ∃ i, j = 9 + 2 * k + i := ⟨j - (9 + 2 * k), by omega⟩
    have h := (by decide : ∀ i < 7, (([27651698, 20466652, 31781447, 22748652, 21148963, 23500276,
      20771111, 30100444] : List Nat).getD i 0).testBit 18 = (i == 0 || i == 2 || decide (5 ≤ i)))
      i (by omega)
    simp only [visit, h1, h2, ite_false, show 9 + 2 * k + i - (9 + 2 * k) = i by omega, h, word,
      Bool.true_and]
    rw [Bool.eq_iff_iff]; simp; omega

theorem pos_in {k n : Nat} (h : pos n = (k, 0)) : ∀ j, j < 16 + 2 * k → pos (n + j) = (k, j)
  | 0, _ => h
  | j + 1, hj => by
    show (if (pos (n + j)).2 + 1 = 16 + 2 * (pos (n + j)).1 then ((pos (n + j)).1 + 1, 0)
      else ((pos (n + j)).1, (pos (n + j)).2 + 1)) = _
    rw [pos_in h j (by omega)]; simp only [show ¬ j + 1 = 16 + 2 * k by omega, ite_false]

theorem pos_block : ∀ k, pos (k * (k + 15)) = (k, 0)
  | 0 => rfl
  | k + 1 => by
    have e : (k + 1) * (k + 1 + 15) = k * (k + 15) + (15 + 2 * k) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have h := pos_in (pos_block k) (15 + 2 * k) (by omega)
    rw [e]; show (if (pos _).2 + 1 = 16 + 2 * (pos _).1 then _ else _) = _
    rw [h]; simp only [show 15 + 2 * k + 1 = 16 + 2 * k by omega, ite_true]

theorem history_centre (b : Nat → Bool) (k j : Nat) (hj : j < 16 + 2 * k) :
    history b (508 + k * (k + 15) + j) 0 = (b k && word k j) := by
  have a : history b (508 + k * (k + 15) + j) = late b (k * (k + 15) + j) := by
    simp only [history, show ¬ 508 + k * (k + 15) + j ≤ 481 by omega,
      show ¬ 508 + k * (k + 15) + j < 508 by omega, ite_false,
      show 508 + k * (k + 15) + j - 508 = k * (k + 15) + j by omega]
  rw [a, ← tile_centre (b k) k j hj]
  have h := paint_strip (core (k * (k + 15) + j)).ext (core (k * (k + 15) + j)).pin
    (strips (core (k * (k + 15) + j)).mem (k * (k + 15) + j) (path b (k * (k + 15) + j))
      (path (fun k => !b k) (k * (k + 15) + j))) (k := 7) (by omega) 18 (by omega)
  refine Eq.trans h ?_
  show (path b (k * (k + 15) + j)).testBit 18 = _
  rw [path, pos_in (pos_block k) j hj]

/-- **One record.** Histories that start with the 481 genuine ticks of the seed, one for every
sequence of choices, all with the same record at every tick. In block `k`, which lasts `16 + 2 k`
ticks, the centre is white throughout or shows `word k`. -/
theorem one_record : ∃ R : Nat → Bool → Bool → Int × Int, ∀ b : Nat → Bool,
    ∃ h : Nat → Int → Bool, (∀ t, t ≤ 481 → h t = cell t) ∧
      (∀ (t : Nat) (i : Int), i < -(t : Int) ∨ (t : Int) < i → h t i = false) ∧
      (∀ t, Passes t (h t) (h (t + 1))) ∧
      (∀ t p q, record t (h t) (h (t + 1)) p q = R t p q) ∧
      ∀ k j, j < 16 + 2 * k → h (508 + k * (k + 15) + j) 0 = (b k && word k j) :=
  ⟨_, fun b => ⟨history b, fun t ht => by simp only [history, ht, ite_true], history_white b,
    history_passes b, history_record b, history_centre b⟩⟩

/-! ### Density and periodicity of the centre -/

/-- The number of black cells among `f 0, …, f (n - 1)`. -/
def blacks (f : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter f).length

theorem blacks_succ (f : Nat → Bool) (n : Nat) :
    blacks f (n + 1) = blacks f n + if f n then 1 else 0 := by
  unfold blacks
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

/-- The black cells of `f` have limiting frequency `a / q`. -/
def Density (f : Nat → Bool) (a q : Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (q * (blacks f n : Int) - a * n).natAbs ≤ n

/-- For the true centre column and `1 / 2` this is Problem 2. -/
theorem density_center : Density center 1 2 ↔ Problem2 := by
  simp only [Density, Problem2, blackCount, blacks, Int.natCast_one, Int.one_mul]; exact Iff.rfl

/-- The visits for frequency `a / q`: visit when the remainders of `k a` by `q` wrap round. -/
def choice (a q k : Nat) : Bool := decide (q ≤ k * a % q + a)

theorem remainder_succ {a q : Nat} (h : a < q) (k : Nat) :
    (k + 1) * a % q + (if choice a q k then q else 0) = k * a % q + a := by
  have h1 := Nat.mod_lt (k * a) (show 0 < q by omega)
  have e : (k + 1) * a % q = (k * a % q + a) % q := by rw [Nat.succ_mul, Nat.mod_add_mod]
  rw [e]; unfold choice
  by_cases c : q ≤ k * a % q + a
  · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]; simp [c]
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [c]

theorem count_grow (f : Nat → Bool) (n : Nat) : ∀ m, blacks f n ≤ blacks f (n + m) ∧
    blacks f (n + m) ≤ blacks f n + m
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | m + 1 => by
    have := count_grow f n m
    rw [← Nat.add_assoc, blacks_succ]; split <;> omega

theorem count_const {f : Nat → Bool} {n : Nat} {c : Bool} : ∀ m, (∀ j, j < m → f (n + j) = c) →
    blacks f (n + m) = blacks f n + if c then m else 0
  | 0, _ => by simp
  | m + 1, h => by
    rw [← Nat.add_assoc, blacks_succ, count_const m (fun j hj => h j (by omega)), h m (by omega)]
    grind

/-- A stream made of blocks `k = 0, 1, …` of length `16 + 2 k`, white or `word k`. -/
def Blocks (f : Nat → Bool) (b : Nat → Bool) : Prop :=
  ∀ k j, j < 16 + 2 * k → f (508 + k * (k + 15) + j) = (b k && word k j)

theorem block_next (k : Nat) : 508 + (k + 1) * (k + 1 + 15) = 508 + k * (k + 15) + (16 + 2 * k) := by
  simp only [Nat.add_mul, Nat.mul_add]; omega

theorem count_block {f b : Nat → Bool} (h : Blocks f b) (k : Nat) :
    ∃ x, blacks f (508 + (k + 1) * (k + 1 + 15)) = blacks f (508 + k * (k + 15)) + x ∧
      if b k then 2 * k + 4 ≤ x ∧ x ≤ 2 * k + 16 else x = 0 := by
  rw [block_next]
  refine ⟨_, (Nat.add_sub_cancel' (count_grow f _ _).1).symm, ?_⟩
  cases c : b k
  · have := count_const (f := f) (n := 508 + k * (k + 15)) (c := false) (16 + 2 * k)
      fun j hj => by rw [h k j hj, c]; rfl
    simp [this]
  · have a := count_const (f := f) (n := 508 + k * (k + 15) + 6) (c := true) (4 + 2 * k) fun j hj => by
      rw [Nat.add_assoc, h k (6 + j) (by omega), c]
      simp [word, show 6 + j ≤ 9 + 2 * k by omega]
    have b1 := count_grow f (508 + k * (k + 15)) 6
    have b2 := count_grow f (508 + k * (k + 15) + 6 + (4 + 2 * k)) 6
    have b3 := count_grow f (508 + k * (k + 15)) (16 + 2 * k)
    rw [show 508 + k * (k + 15) + 6 + (4 + 2 * k) + 6 = 508 + k * (k + 15) + (16 + 2 * k) by omega] at b2
    simp only [ite_true] at a ⊢; omega

/-- At the start of block `k` the excess is `-2 k` times a remainder, up to a multiple of `k`. -/
theorem excess_block {f : Nat → Bool} {a q : Nat} (hq : a < q) (h : Blocks f (choice a q)) : ∀ k : Nat,
    ((q : Int) * blacks f (508 + k * (k + 15)) - a * (508 + k * (k + 15) : Nat) +
      2 * k * (k * a % q : Nat)).natAbs ≤ q * (34 * k + 508)
  | 0 => by
    have : blacks f 508 ≤ 508 := by
      have := (count_grow f 0 508).2
      rwa [Nat.zero_add, show blacks f 0 = 0 from rfl, Nat.zero_add] at this
    have h1 : q * blacks f 508 ≤ q * 508 := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    omega
  | k + 1 => by
    have ih := excess_block hq h k
    obtain ⟨x, hx, hy⟩ := count_block h k
    have r := remainder_succ hq k
    have r1 := Nat.mod_lt ((k + 1) * a) (show 0 < q by omega)
    rw [hx, block_next]
    generalize blacks f (508 + k * (k + 15)) = B at *
    generalize 508 + k * (k + 15) = n at *
    generalize (k + 1) * a % q = M' at *
    generalize k * a % q = M at *
    have e : ∃ y : Nat, y ≤ 16 ∧ (q : Int) * (B + x : Nat) - a * (n + (16 + 2 * k) : Nat) +
        2 * (k + 1 : Nat) * M' = (q * B - a * n + 2 * k * M) + (q * y - 16 * a + 2 * M') := by
      cases c : choice a q k <;> simp only [c, ite_true, ite_false, Bool.false_eq_true] at r hy
      · subst hy
        have : (M' : Int) = M + a := by omega
        exact ⟨0, by omega, by rw [this]; grind⟩
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * k + y := ⟨x - 2 * k, by omega⟩
        have : (M' : Int) = M + a - q := by omega
        exact ⟨y, by omega, by rw [this]; grind⟩
    obtain ⟨y, hy1, e⟩ := e
    have hy2 : q * y ≤ q * 16 := Nat.mul_le_mul_left _ hy1
    rw [e, show q * (34 * (k + 1) + 508) = q * (34 * k + 508) + 34 * q by grind]
    omega

theorem pos_sum : ∀ u, u = (pos u).1 * ((pos u).1 + 15) + (pos u).2
  | 0 => rfl
  | u + 1 => by
    have ih := pos_sum u
    have := block_next (pos u).1
    simp only [pos]; split
    · simp only; omega
    · simp only; omega

theorem density_blocks {f : Nat → Bool} {a q : Nat} (hq : a < q) (h : Blocks f (choice a q)) :
    Density f a q := by
  -- the excess grows at most linearly in the number of blocks, the time quadratically
  have key : ∀ k j, j < 16 + 2 * k → ((q : Int) * blacks f (508 + k * (k + 15) + j) -
      a * (508 + k * (k + 15) + j : Nat)).natAbs ≤ q * (38 * k + 524) := by
    intro k j hj
    have e := excess_block hq h k
    have r1 := Nat.mod_lt (k * a) (show 0 < q by omega)
    have g := count_grow f (508 + k * (k + 15)) j
    generalize blacks f (508 + k * (k + 15) + j) = B' at *
    generalize blacks f (508 + k * (k + 15)) = B at *
    generalize 508 + k * (k + 15) = n at *
    generalize k * a % q = M at *
    obtain ⟨y, rfl⟩ : ∃ y, B' = B + y := ⟨B' - B, by omega⟩
    have h1 : q * y ≤ q * (16 + 2 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 : a * j ≤ q * (16 + 2 * k) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * k * M ≤ 2 * k * q := Nat.mul_le_mul_left _ (by omega)
    have e1 : (q : Int) * (B + y : Nat) - a * (n + j : Nat) =
      (q * B - a * n + 2 * k * M) + (q * y : Nat) - (a * j : Nat) - (2 * k * M : Nat) := by grind
    have e2 : q * (38 * k + 524) = q * (34 * k + 508) + q * (16 + 2 * k) + 2 * k * q := by grind
    rw [e1, e2]; omega
  intro K hK
  refine ⟨508 + K * (q * (38 * (K * (q * 562)) + 524)), fun n hn => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, n = 508 + u := ⟨n - 508, by omega⟩
  have s := pos_sum u
  have l := pos_lt u
  generalize (pos u).1 = k at s l
  generalize (pos u).2 = j at s l
  subst s
  have b := key k j l
  rw [← Nat.add_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left K b) ?_
  by_cases c : k ≤ K * (q * 562)
  · refine Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_left q
      (Nat.add_le_add_right (Nat.mul_le_mul_left 38 c) 524))) ?_
    omega
  · have h1 : q * (38 * k + 524) ≤ q * (562 * k) := Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.mul_le_mul_right k (show K * (q * 562) ≤ k by omega)
    have h3 := Nat.mul_le_mul_left K h1
    have h4 : K * (q * (562 * k)) = K * (q * 562) * k := by grind
    have h5 : k * (k + 15) = k * k + k * 15 := Nat.mul_add _ _ _
    omega

/-- Endlessly many blocks of each kind exclude an eventual period. -/
theorem aperiodic_blocks {f b : Nat → Bool} (h : Blocks f b) (h0 : ∀ K, ∃ k, K ≤ k ∧ b k = false)
    (h1 : ∀ K, ∃ k, K ≤ k ∧ b k = true) : ¬EventuallyPeriodic f := by
  rintro ⟨T, P, hP, hf⟩
  obtain ⟨k, hk, bk⟩ := h0 (T + P)
  -- a white block longer than the period makes everything after it white
  have w : ∀ m, f (508 + k * (k + 15) + m) = false := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases c : m < 16 + 2 * k
      · rw [h k m c, bk]; rfl
      · have := hf (508 + k * (k + 15) + (m - P))
          (by have := Nat.le_mul_of_pos_right k (show 0 < k + 15 by omega); omega)
        rw [show 508 + k * (k + 15) + (m - P) + P = 508 + k * (k + 15) + m by omega] at this
        rw [this]; exact ih _ (by omega)
  obtain ⟨l, hl, bl⟩ := h1 k
  have e := h l 6 (by omega)
  have le : k * (k + 15) ≤ l * (l + 15) := Nat.mul_le_mul hl (by omega)
  have := w (l * (l + 15) - k * (k + 15) + 6)
  rw [show 508 + k * (k + 15) + (l * (l + 15) - k * (k + 15) + 6) = 508 + l * (l + 15) + 6 by omega,
    e, bl] at this
  simp [word] at this
  omega

theorem choice_both {a q : Nat} (h0 : 0 < a) (hq : a < q) (c : Bool) (K : Nat) :
    ∃ k, K ≤ k ∧ choice a q k = c := by
  refine Classical.byContradiction fun hn => ?_
  have hc : ∀ k, K ≤ k → choice a q k = !c := fun k hk => by
    cases h : choice a q k <;> cases c <;> first | rfl | exact absurd ⟨k, hk, h⟩ hn
  -- the remainders would move by the same nonzero amount for ever
  have run : ∀ m, (K + m) * a % q + (if !c then m * (q - a) else 0) =
      K * a % q + (if !c then 0 else m * a) := by
    intro m
    induction m with
    | zero => cases c <;> simp
    | succ m ih =>
      have r := remainder_succ hq (K + m)
      rw [hc _ (by omega)] at r
      have e1 : (m + 1) * (q - a) = m * (q - a) + (q - a) := Nat.succ_mul m (q - a)
      have e2 : (m + 1) * a = m * a + a := Nat.succ_mul m a
      rw [← Nat.add_assoc]
      cases c <;> simp at r ih ⊢ <;> omega
  have r := run q
  have l1 := Nat.mod_lt (K * a) (show 0 < q by omega)
  have l2 := Nat.mod_lt ((K + q) * a) (show 0 < q by omega)
  have p1 : q ≤ q * (q - a) := Nat.le_mul_of_pos_right _ (by omega)
  have p2 : q ≤ q * a := Nat.le_mul_of_pos_right _ h0
  cases c <;> simp at r <;> omega

/-! ### Main theorems -/

/-- A claimed history of the seed: 481 genuine ticks, white outside the light cone, and claimed
steps throughout, with record `R`. -/
structure History (R : Nat → Bool → Bool → Int × Int) (h : Nat → Int → Bool) : Prop where
  genuine : ∀ t, t ≤ 481 → h t = cell t
  cone : ∀ (t : Nat) (i : Int), i < -(t : Int) ∨ (t : Int) < i → h t i = false
  passes : ∀ t, Passes t (h t) (h (t + 1))
  record_eq : ∀ t p q, record t (h t) (h (t + 1)) p q = R t p q

/-- **One record for every rational density.** One record belongs to a history whose centre is white
from tick 508 on and, for every fraction `a / q` strictly between 0 and 1, to a history whose centre
is not eventually periodic and has density `a / q`. -/
theorem one_record_every_density : ∃ R : Nat → Bool → Bool → Int × Int,
    (∃ h, History R h ∧ ∀ t, 508 ≤ t → h t 0 = false) ∧
    ∀ a q : Nat, 0 < a → a < q → ∃ h, History R h ∧
      ¬EventuallyPeriodic (fun t => h t 0) ∧ Density (fun t => h t 0) a q := by
  obtain ⟨R, hR⟩ := one_record
  refine ⟨R, ?_, fun a q h0 hq => ?_⟩
  · obtain ⟨h, h1, h2, h3, h4, h5⟩ := hR fun _ => false
    refine ⟨h, ⟨h1, h2, h3, h4⟩, fun t ht => ?_⟩
    have := h5 _ _ (pos_lt (t - 508))
    rwa [Nat.add_assoc, ← pos_sum, show 508 + (t - 508) = t by omega, Bool.false_and] at this
  · obtain ⟨h, h1, h2, h3, h4, h5⟩ := hR (choice a q)
    exact ⟨h, ⟨h1, h2, h3, h4⟩, aperiodic_blocks h5 (choice_both h0 hq false) (choice_both h0 hq true),
      density_blocks hq h5⟩

/-- **The record does not decide either question.** Two claimed histories with the same record at
every tick: in one the centre is eventually periodic without density one half, in the other it is
not eventually periodic and has density one half. -/
theorem record_decides_neither : ∃ R h h', History R h ∧ History R h' ∧
    EventuallyPeriodic (fun t => h t 0) ∧ ¬Density (fun t => h t 0) 1 2 ∧
    ¬EventuallyPeriodic (fun t => h' t 0) ∧ Density (fun t => h' t 0) 1 2 := by
  obtain ⟨R, ⟨h, hh, hw⟩, hd⟩ := one_record_every_density
  obtain ⟨h', hh', ha, hd'⟩ := hd 1 2 (by decide) (by decide)
  refine ⟨R, h, h', hh, hh', ⟨508, 1, by decide, fun t ht => ?_⟩, fun hx => ?_, ha, hd'⟩
  · show h (t + 1) 0 = h t 0
    rw [hw t ht, hw _ (by omega)]
  · obtain ⟨N, hN⟩ := hx 2 (by decide)
    have c := count_const (f := fun t => h t 0) (n := 508) (c := false) (N + 2000)
      fun j _ => hw _ (by omega)
    have := (count_grow (fun t => h t 0) 0 508).2
    have z : blacks (fun t => h t 0) 0 = 0 := rfl
    have := hN (508 + (N + 2000)) (by omega)
    simp only [Nat.zero_add, Bool.false_eq_true, ite_false] at *
    omega
end Rule30EventRecord
end Ruliology.CellularAutomata

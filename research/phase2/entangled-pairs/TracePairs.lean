import Ruliology.CellularAutomata.Rule30LightCone

/-! A finite exact null law. With all other seed bits fixed, any requested
word of off-characteristic XORs has exactly one assignment of the pivot bits. -/
namespace TracePairs
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)
abbrev Row := Int → Bool

structure Read where
  pivot : Int
  bit : Row → Bool
  sense : ∀ x y, (∀ z, pivot < z → x z = y z) → (bit x = bit y ↔ x pivot = y pivot)

theorem Read.congr (r : Read) {x y : Row} (same : ∀ z, r.pivot ≤ z → x z = y z) :
    r.bit x = r.bit y :=
  (r.sense x y (fun z hz => same z (by omega))).2 (same _ (by omega))

def cell (i : Int) (t : Nat) : Read where
  pivot := i-t
  bit x := evol x t i
  sense x y east := by
    constructor
    · intro eq
      apply Classical.byContradiction
      intro ne
      have flip : x (i-t) = !y (i-t) := by
        cases hx : x (i-t) <;> cases hy : y (i-t) <;> simp_all
      have rel := evol_flip_leftmost t i (fun q h _ => east q h) flip
      rw [eq] at rel
      cases e : evol y t i <;> simp [e] at rel
    · intro atPivot
      apply evol_window
      intro z hz _
      by_cases e : z=i-t
      · rwa [e]
      · exact east z (by omega)

def xorRead (a b : Read) (distinct : a.pivot ≠ b.pivot) : Read where
  pivot := min a.pivot b.pivot
  bit x := xor (a.bit x) (b.bit x)
  sense x y east := by
    by_cases ord : a.pivot < b.pivot
    · have small : min a.pivot b.pivot = a.pivot := by omega
      rw [small] at east ⊢
      have same := b.congr (x := x) (y := y) (fun z hz => east z (by omega))
      rw [same, Bool.xor_left_inj]
      exact a.sense x y east
    · have small : min a.pivot b.pivot = b.pivot := by omega
      rw [small] at east ⊢
      have same := a.congr (x := x) (y := y) (fun z hz => east z (by omega))
      rw [same, Bool.xor_right_inj]
      exact b.sense x y east

private def repair (r : Read) (x : Row) (target : Bool) : Row :=
  fun z => if z = r.pivot ∧ r.bit x ≠ target then !x z else x z

private theorem repair_away (r : Read) (x : Row) (b : Bool) (z : Int) (h : z ≠ r.pivot) :
    repair r x b z = x z := by simp [repair,h]

private theorem third_bit (a b c : Bool) (h : a ≠ b) (g : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem repair_hits (r : Read) (x : Row) (b : Bool) : r.bit (repair r x b) = b := by
  by_cases h : r.bit x = b
  · have eq : repair r x b = x := by funext z; simp [repair,h]
    rwa [eq]
  · have neq : r.bit (repair r x b) ≠ r.bit x := by
      intro eq
      have same := (r.sense _ _ (fun z hz => repair_away r x b z (by omega))).1 eq
      simp [repair,h] at same
    exact third_bit _ _ _ neq (Ne.symm h)

def Ordered (r : Nat → Read) (n : Nat) :=
  ∀ i j, i < j → j < n → (r j).pivot < (r i).pivot

def Fits (r : Nat → Read) (n : Nat) (base : Row) (word : Nat → Bool) (x : Row) :=
  (∀ z, (∀ i, i < n → z ≠ (r i).pivot) → x z = base z) ∧
  (∀ i, i < n → (r i).bit x = word i)

/-- Exact finite-fibre count, expressed as unique reconstruction conditional
on every seed bit outside the listed pivots. -/
theorem finite_fibre (r : Nat → Read) (n : Nat) (ord : Ordered r n)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits r n base word x ∧ ∀ y, Fits r n base word y → y = x := by
  have existsFit (m : Nat) (hm : m ≤ n) : ∃ x, Fits r m base word x := by
    induction m with
    | zero => exact ⟨base, fun _ _ => rfl, by intro i hi; omega⟩
    | succ m ih =>
      obtain ⟨x, out, obs⟩ := ih (by omega)
      let y := repair (r m) x (word m)
      refine ⟨y, ?_, ?_⟩
      · intro z away
        exact (repair_away _ _ _ _ (away m (by omega))).trans (out z (fun i hi => away i (by omega)))
      · intro i hi
        by_cases eq : i = m
        · subst i; exact repair_hits _ _ _
        · have lt : i < m := by omega
          have order := ord i m lt (by omega)
          exact ((r i).congr (fun z hz => repair_away _ _ _ _ (by omega))).trans (obs i lt)
  obtain ⟨x, hx⟩ := existsFit n (by omega)
  refine ⟨x,hx,?_⟩
  intro y hy
  have piv (i : Nat) (hi : i < n) : y (r i).pivot = x (r i).pivot := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply ((r i).sense y x ?_).1 ((hy.2 _ hi).trans (hx.2 _ hi).symm)
      intro z hz
      by_cases mem : ∃ j, j<n ∧ z=(r j).pivot
      · obtain ⟨j,hj,rfl⟩ := mem
        have lt : j < i := by
          by_cases eq : i=j
          · subst j; omega
          · by_cases gt : i < j
            · have := ord i j gt hj; omega
            · omega
        exact ih j lt hj
      · have away : ∀ j, j<n → z ≠ (r j).pivot := fun j hj eq => mem ⟨j,hj,eq⟩
        exact (hy.1 z away).trans (hx.1 z away).symm
  funext z
  by_cases mem : ∃ i, i<n ∧ z=(r i).pivot
  · obtain ⟨i,hi,rfl⟩ := mem
    exact piv i hi
  · have away : ∀ i, i<n → z ≠ (r i).pivot := fun i hi eq => mem ⟨i,hi,eq⟩
    exact (hy.1 z away).trans (hx.1 z away).symm

def pairRead (a b : Int) (u v : Nat) (offRay : a-u ≠ b-v) (t : Nat) : Read :=
  xorRead (cell a (t+u)) (cell b (t+v)) (by dsimp [cell]; omega)

theorem pair_fibre (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (n : Nat)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (pairRead a b u v h) n base word x ∧
      ∀ y, Fits (pairRead a b u v h) n base word y → y = x := by
  apply finite_fibre
  intro i j hij _
  dsimp [pairRead,xorRead,cell]
  omega

private def stage (r : Nat → Read) (bits : Nat → Bool) (base : Row) : Nat → Row
  | 0 => base
  | n+1 => repair (r n) (stage r bits base n) (bits n)

/-- List the more eastern pivot block first. The opposite order of the two
blocks is covered by exchanging the sites and starting ages. -/
def jointRead (a b : Int) (u v m t : Nat) : Read :=
  if t < m then cell b (v+t) else cell a (u+(t-m))

/-- Even overlapping geometric cones give 2m independent observed colours
when the two intervals of westernmost ancestors are disjoint. -/
theorem joint_fibre (a b : Int) (u v m : Nat) (apart : a-u+m ≤ b-v)
    (base : Row) (word : Nat → Bool) :
    ∃ x, Fits (jointRead a b u v m) (2*m) base word x ∧
      ∀ y, Fits (jointRead a b u v m) (2*m) base word y → y = x := by
  apply finite_fibre
  intro i j before hj
  by_cases bi : i < m <;> by_cases bj : j < m <;> simp [jointRead,bi,bj,cell] <;> omega

/-- A canonical infinite completion, stabilizing each seed site after its pivot. -/
def completion (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (bits : Nat → Bool) (base : Row) :
    Row := fun z => stage (pairRead a b u v h) bits base ((min (a-u) (b-v) - z + 1).toNat) z

theorem completion_spec (a b : Int) (u v : Nat) (h : a-u ≠ b-v) (bits : Nat → Bool)
    (base : Row) :
    (∀ z, min (a-u) (b-v) < z → completion a b u v h bits base z = base z) ∧
    (∀ t, xor (evol (completion a b u v h bits base) (t+u) a)
      (evol (completion a b u v h bits base) (t+v) b) = bits t) := by
  let r := pairRead a b u v h
  let c := min (a-u) (b-v)
  have pivot (t : Nat) : (r t).pivot = c - t := by dsimp [r,c,pairRead,xorRead,cell]; omega
  have stable (z : Int) (n m : Nat) (hm : n ≤ m) (above : c-n < z) :
      stage r bits base m z = stage r bits base n z := by
    induction m with
    | zero =>
      obtain rfl : n=0 := by omega
      rfl
    | succ m ih =>
      by_cases same : n=m+1
      · rw [same]
      · rw [stage, repair_away _ _ _ _ (by rw [pivot]; omega)]
        exact ih (by omega)
  constructor
  · intro z hz
    change stage r bits base (c-z+1).toNat z = base z
    have n : (c-z+1).toNat = 0 := by dsimp [c] at *; omega
    rw [n]; rfl
  · intro t
    change (r t).bit _ = bits t
    apply Eq.trans ((r t).congr (y := stage r bits base (t+1)) ?_)
    · exact repair_hits _ _ _
    intro z hz
    rw [pivot] at hz
    change stage r bits base (c-z+1).toNat z = _
    exact (stable z (c-z+1).toNat (t+1) (by omega) (by omega)).symm

/-- Arbitrarily long strings of white immediately after a black cell in the east. -/
def SparseEast (x : Row) := ∀ w : Nat, ∃ r : Int, 0 < r ∧ x r = true ∧
    ∀ z, r < z → z ≤ r+w → x z = false

private theorem zero_evol (t : Nat) (i : Int) : evol (fun _ => false) t i = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [evol, ih, Ruliology.CellularAutomata.Rule30Jen.rule]

theorem sparse_survives (x : Row) (s : SparseEast x) (t : Nat) :
    ∃ i : Nat, evol x t i = true := by
  obtain ⟨r,hr,lit,empty⟩ := s (2*t)
  have signal := evol_flip_leftmost (x := fun _ => false) (x' := x) t (r+t)
    (fun z lo hi => empty z (by omega) (by omega))
    (by simpa using lit)
  exact ⟨(r+t).toNat, by simpa [zero_evol, Int.toNat_of_nonneg (show 0 ≤ r+t by omega)] using signal⟩

theorem joined_busy {x : Row} (s : SparseEast x) (same : ∀ t, evol x t 0 = evol x t 1) :
    ¬ ∃ T b, ∀ t, T ≤ t → evol x t 0 = b := by
  rintro ⟨T,b,centre⟩
  have east (t : Nat) (ht : T ≤ t) : evol x t 1 = b := (same t).symm.trans (centre t ht)
  cases b with
  | true =>
    have atNext := east (T+1) (by omega)
    change Ruliology.CellularAutomata.Rule30Jen.rule (evol x T 0) (evol x T 1) _ = true at atNext
    simp [Ruliology.CellularAutomata.Rule30Jen.rule, centre T (by omega),east T (by omega)] at atNext
  | false =>
    have white (n : Nat) : ∀ t, T ≤ t → evol x t (n : Int) = false ∧
        evol x t ((n : Int)+1) = false := by
      induction n with
      | zero => exact fun t ht => ⟨centre t ht, east t ht⟩
      | succ n ih =>
        intro t ht
        obtain ⟨left,mid⟩ := ih t ht
        refine ⟨mid,?_⟩
        have step := (ih (t+1) (by omega)).2
        simpa [evol,Ruliology.CellularAutomata.Rule30Jen.rule,left,mid] using step
    obtain ⟨i,lit⟩ := sparse_survives x s T
    rw [(white i T (by omega)).1] at lit
    contradiction

private noncomputable def powers : Row := fun z => open Classical in decide (∃ k : Nat, z = (2^k : Nat))

private theorem sparse_powers : SparseEast powers := by
  intro w
  let r : Nat := 2^w
  refine ⟨(r : Int), Int.ofNat_lt.mpr (Nat.two_pow_pos w), ?_, ?_⟩
  · simpa [powers] using (show ∃ k : Nat, (r : Int) = (2^k : Nat) from ⟨w,rfl⟩)
  · intro z lo hi
    simp only [powers,decide_eq_false_iff_not]
    rintro ⟨k,rfl⟩
    have low : 2^w < 2^k := Int.ofNat_lt.mp lo
    have high : 2^k ≤ 2^w+w := Int.ofNat_le.mp hi
    have gt : w < k := by
      by_cases le : k ≤ w
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) le
        omega
      · omega
    have large := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w+1 ≤ k)
    rw [Nat.pow_succ] at large
    have := @Nat.lt_two_pow_self w
    omega

/-- An infinite spatially aperiodic seed has two fixed adjacent columns that
are identical at every tick and change infinitely often. -/
theorem exists_busy_twins :
    ∃ x : Row, (∀ p : Nat, 0 < p → ¬ ∀ z : Int, x (z+p) = x z) ∧
      (∀ t, evol x t 0 = evol x t 1) ∧ ¬ ∃ T b, ∀ t, T ≤ t → evol x t 0 = b := by
  let x := completion 0 1 0 0 (by decide) (fun _ => false) powers
  have spec := completion_spec 0 1 0 0 (by decide) (fun _ => false) powers
  have fixed (z : Int) (pos : 0 < z) : x z = powers z := spec.1 z (by omega)
  have s : SparseEast x := by
    intro w
    obtain ⟨r,hr,lit,white⟩ := sparse_powers w
    exact ⟨r,hr,(fixed r hr).trans lit,fun z lo hi => (fixed z (by omega)).trans (white z lo hi)⟩
  have same (t : Nat) : evol x t 0 = evol x t 1 := by
    have h : xor (evol x t 0) (evol x t 1) = false := spec.2 t
    simpa using h
  refine ⟨x,?_,same,joined_busy s same⟩
  intro p hp per
  obtain ⟨r,_,lit,white⟩ := s p
  have dark := white (r+p) (by omega) (by omega)
  rw [per,lit] at dark
  contradiction

end TracePairs

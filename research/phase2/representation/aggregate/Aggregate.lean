import Signed

/-!
Two signed correction laws. A rectangle has two scalar inputs, two scalar
outputs and an integer charge. The charge with the input suffices for
both outputs. For the seed we also determine the exact precision of the
endpoint-free bulk forecast at every positive time displacement.
-/
namespace PhaseTwo.Aggregate
open PhaseTwo.Signed Ruliology.CellularAutomata.Rule30RightPeriods

/-- Right depth j starts the interval, including its shallower endpoint. -/
def strip (a : Nat → Bool) (j : Nat) : Nat → Int
  | 0 => 0
  | k+1 => bit (a j) - 2 * strip a (j+1) k

def side (a : Nat → Bool) (j : Nat) := flux (prev a j) (prev (prev a) j)

theorem line (a : Nat → Bool) (j k : Nat) :
    strip (child a) j k = 3 * strip a j k - 2 * strip (mark a) j k
      - side a j + (-2)^k * side a (j+k) := by
  induction k generalizing j with
  | zero => simp [strip]; omega
  | succ k ih =>
    rw [strip, strip, strip, ih, show j+1+k = j+(k+1) by omega, Int.pow_succ]
    unfold child mark side
    rw [local_balance, prev, prev]
    grind

def pack (f : Nat → Int) : Nat → Int
  | 0 => 0
  | h+1 => 3 * pack f h + f h

def D (a : Nat → Nat → Bool) (j : Nat) := pack (fun t => side (a t) j)
def C (a : Nat → Nat → Bool) (j k : Nat) := pack (fun t => strip (mark (a t)) j k)

theorem rectangle (a : Nat → Nat → Bool) (j k h : Nat)
    (valid : ∀ t, t < h → a (t+1) = child (a t)) :
    3^h * strip (a 0) j k - D a j h - 2 * C a j k h =
      strip (a h) j k - (-2)^k * D a (j+k) h := by
  induction h with
  | zero => simp [D, C, pack]
  | succ h ih =>
    specialize ih (fun t ht => valid t (by omega))
    rw [valid h (by omega), line, Int.pow_succ]
    unfold C D at *
    rw [pack, pack, pack]
    grind

/-- Uniqueness of a signed binary block with any integer above it. -/
theorem separate (a b : Nat → Bool) (j k : Nat) (e f : Int)
    (eq : strip a j k - (-2)^k * e = strip b j k - (-2)^k * f) :
    e = f ∧ ∀ i, i < k → a (j+i) = b (j+i) := by
  induction k generalizing j with
  | zero => simpa [strip] using eq
  | succ k ih =>
    rw [strip, strip, Int.pow_succ, Int.mul_right_comm _ _ e, Int.mul_right_comm _ _ f] at eq
    have head : a j = b j := by
      cases h : a j <;> cases g : b j <;> simp [h, g, bit] at eq ⊢ <;> omega
    rw [head] at eq
    obtain ⟨he, ht⟩ := ih (j+1) (by omega)
    refine ⟨he, ?_⟩
    intro i hi
    cases i with
    | zero => exact head
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using ht i (by omega)

theorem trit_bounds (a : Nat → Bool) (j : Nat) : -1 ≤ side a j ∧ side a j ≤ 1 := by
  unfold side
  generalize prev (prev a) j = c
  generalize prev a j = b
  cases b <;> cases c <;> decide

theorem unpack (a b : Nat → Nat → Bool) (j h : Nat)
    (eq : D a j h = D b j h) : ∀ t, t < h → side (a t) j = side (b t) j := by
  induction h with
  | zero => intro t ht; omega
  | succ h ih =>
    change 3 * D a j h + side (a h) j = 3 * D b j h + side (b h) j at eq
    have := trit_bounds (a h) j
    have := trit_bounds (b h) j
    intro t ht
    by_cases e : t = h
    · subst t; omega
    exact ih (by omega) t (by omega)

/-- The packed output determines both lower digits and the entire side. -/
theorem both_exits (a b : Nat → Nat → Bool) (j k h : Nat)
    (eq : strip (a h) j k - (-2)^k * D a (j+k) h =
          strip (b h) j k - (-2)^k * D b (j+k) h) :
    (∀ i, i < k → a h (j+i) = b h (j+i)) ∧
    (∀ t, t < h → side (a t) (j+k) = side (b t) (j+k)) := by
  obtain ⟨he, hb⟩ := separate _ _ _ _ _ _ eq
  exact ⟨hb, unpack _ _ _ _ he⟩

/-- Whatever the start time, the first failure of a period flips an
entire diagonal. The last factor in the signed row difference is odd. -/
theorem mismatch (j h : Nat) (hp : Per j h) (hn : ¬ Per (j+1) h) (t : Nat) :
    ∃ z : Int, X (t+h) - X t = 2^(j+1) * (2*z+1) := by
  obtain ⟨u, hu⟩ := prefix_whole (t+h) (j+2)
  obtain ⟨v, hv⟩ := prefix_whole t (j+2)
  rw [PhaseTwo.Signed.read, prefix_agree t h j hp] at hu
  rw [PhaseTwo.Signed.read] at hv
  have hc : row (t+h) (j+1) = !row t (j+1) := antiperiod hp hn t
  have ho : ∃ a : Int, (-1:Int)^(j+1) *
      (bit (row (t+h) (j+1)) - bit (row t (j+1))) = 2*a+1 := by
    have sig (k : Nat) : (-1:Int)^k = 1 ∨ (-1:Int)^k = -1 := by
      induction k with
      | zero => decide
      | succ k ih => rw [Int.pow_succ]; omega
    rcases sig (j+1) with q|q <;> rw [hc,q] <;>
      cases row t (j+1) <;> (first | exact ⟨0, by decide⟩ | exact ⟨-1, by decide⟩)
  obtain ⟨a, ha⟩ := ho
  have he : (-2:Int)^(j+1) = (-1:Int)^(j+1)*2^(j+1) := by rw [← Int.mul_pow]; rfl
  refine ⟨u-v+a, ?_⟩
  rw [hu,hv,he, Int.pow_succ _ (j+1)]
  grind

/-- Sharp precision of an endpoint-free increment for the total correction. -/
theorem forecast (t j h : Nat) (hp : Per j h) (hn : ¬ Per (j+1) h) :
    ∃ z : Int, 2 * (corrections 0 (t+h) - corrections 0 t) -
      3^t * (3^h - 1) = 2^(j+1) * (2*z+1) := by
  obtain ⟨u, hu⟩ := mismatch j h hp hn t
  have a := jump 0 (t+h)
  have b := jump 0 t
  rw [Nat.zero_add, show X 0 = 1 by rfl, Int.pow_add] at a
  rw [Nat.zero_add, show X 0 = 1 by rfl] at b
  exact ⟨-u-1, by grind⟩

theorem last_period (h : Nat) (pos : h > 0) :
    ∃ j, Per j h ∧ ¬ Per (j+1) h := by
  have non : ¬Per (2*h) h := by
    intro g
    have a := g 0
    rw [Nat.zero_add, R_init (by omega)] at a
    have b := R_half (j := 2*h) (by omega)
    rw [show (2*h+1)/2 = h by omega, a] at b
    contradiction
  suffices ∀ i, ¬ Per i h → ∃ j, Per j h ∧ ¬ Per (j+1) h from this _ non
  intro i
  induction i with
  | zero => exact fun g => False.elim (g (per_zero _))
  | succ i ih =>
    intro fail
    by_cases e : Per i h
    · exact ⟨i,e,fail⟩
    · exact ih e

/-- For displacements divisible by eight, the bit of the cumulative
sum which changes first is determined by the displacement alone. -/
theorem sum_distance (t r q : Nat) :
    let h := (2*q+1)*2^(r+3)
    ∃ z : Int, corrections 0 (t+h) - corrections 0 t =
      2^(r+4) * (2*z+1) := by
  dsimp only
  obtain ⟨a,ha⟩ := row_difference t r (2*q+1)
  obtain ⟨b,hb⟩ := lifts r q
  have odd (i : Nat) : ∃ c : Int, 3^i = 2*c+1 := by
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨3*c+1, by rw [Int.pow_succ]; omega⟩
  obtain ⟨c,hc⟩ := odd t
  have s := jump 0 (t+(2*q+1)*2^(r+3))
  have u := jump 0 t
  rw [Nat.zero_add, show X 0 = 1 by rfl, Int.pow_add, hb,hc] at s
  rw [Nat.zero_add, show X 0 = 1 by rfl,hc] at u
  refine ⟨b+c+2*b*c-a, ?_⟩
  rw [Int.pow_succ _ (r+5), Int.pow_succ _ (r+4)] at ha
  rw [Int.pow_succ _ (r+4)] at s
  grind

#print axioms rectangle
#print axioms both_exits
#print axioms forecast
#print axioms last_period
#print axioms sum_distance
end PhaseTwo.Aggregate

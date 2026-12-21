import Ruliology.CellularAutomata.Rule30Prize
import Std

/-!
# Identical complete event words in adjacent Rule 30 columns

Time is the first coordinate. Only the rule at sites 1, 2 and 3 is used.
Read an event word as the current colours from birth through death inclusive.
The next white colour witnesses an empty event and lies outside the word.
-/

namespace EventCopies

abbrev Grid := Nat → Nat → Bool

def Evol (X : Grid) : Prop :=
  ∀ t j, j < 3 → X (t+1) (j+1) = (X t j ^^ (X t (j+1) || X t (j+2)))

structure Complete (X : Grid) (j t n : Nat) : Prop where
  length : 2 ≤ n
  before : ∀ u, u < t → t ≤ u+2 → X u j = false
  born : X t j = true
  ends : X (t+(n-1)) j = false
  empty : X (t+n) j = false
  noGap : ∀ i, i+1 < n → X (t+i) j = false → X (t+(i+1)) j = true

structure Copies (X : Grid) (a b n : Nat) : Prop where
  west : Complete X 0 a n
  east : Complete X 1 b n
  same : ∀ i, i < n → X (a+i) 0 = X (b+i) 1

def word (X : Grid) (a : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => word X a k ++ [X (a+k) 0]

variable {X : Grid} {a b n : Nat}

theorem noEastOne (r : Evol X) (h : Copies X a (a+1) n) : False := by
  have hn := h.west.length
  have e := r (a+1) 0 (by decide)
  rw [h.east.born, ← h.same 1 (by omega)] at e
  cases v : X (a+1) 0 <;> simp [v] at e

theorem noEastTwo (r : Evol X) (h : Copies X a (a+2) n) : False := by
  have hn := h.east.length
  have last : X (a+2+(n-2)) 1 = true := by
    apply Bool.not_eq_false _ |>.mp
    intro hn'
    have z := h.east.noGap (n-2) (by omega) hn'
    rw [show n-2+1 = n-1 by omega, h.east.ends] at z
    contradiction
  have e := r (a+2+(n-2)) 0 (by decide)
  rw [last, show a+2+(n-2)+1 = a+2+(n-1) by omega, h.east.ends,
      show a+2+(n-2) = a+n by omega, h.west.empty] at e
  simp at e

/- The following three local obstructions use coordinates relative to two
ticks before the western birth. -/

theorem blockZero (r : Evol X)
    (c1 : X 1 0 = false) (c3 : X 3 0 = false)
    (e1 : X 1 1 = false) (e2 : X 2 1 = true) (e3 : X 3 1 = false)
    (e4 : X 4 1 = true) : False := by
  have f1 := r 1 0 (by decide)
  simp [c1,e1,e2] at f1
  have f2 := r 1 1 (by decide)
  simp [e1,f1] at f2
  have f3 := r 2 1 (by decide)
  simp [e2,f2] at f3
  have q := r 3 0 (by decide)
  simp [c3,e3,f3,e4] at q

theorem blockTwo (r : Evol X)
    (c5 : X 5 0 = false) (c7 : X 7 0 = false)
    (e5 : X 5 1 = false) (e6 : X 6 1 = true) (e7 : X 7 1 = false)
    (e8 : X 8 1 = true) : False := by
  have f5 := r 5 0 (by decide)
  simp [c5,e5,e6] at f5
  have f6 := r 5 1 (by decide)
  simp [e5,f5] at f6
  have f7 := r 6 1 (by decide)
  simp [e6,f6] at f7
  have q := r 7 0 (by decide)
  simp [c7,e7,f7,e8] at q

theorem blockOne (r : Evol X)
    (c0 : X 0 0 = false) (c3 : X 3 0 = true) (c6 : X 6 0 = true)
    (e0 : X 0 1 = false) (e1 : X 1 1 = true) (e2 : X 2 1 = true)
    (e3 : X 3 1 = false) (e4 : X 4 1 = true) (e5 : X 5 1 = true)
    (e6 : X 6 1 = false) (e7 : X 7 1 = true) : False := by
  have f0 := r 0 0 (by decide)
  simp [c0,e0,e1] at f0
  have f1 := r 0 1 (by decide)
  simp [e0,f0] at f1
  have f2 := r 1 1 (by decide)
  simp [e1,f1] at f2
  have f3 := r 3 0 (by decide)
  simp [c3,e3,e4] at f3
  have g2 := r 2 1 (by decide)
  simp [f2,e2,f3] at g2
  have g3 := r 2 2 (by decide)
  simp [f2,g2] at g3
  have f4 := r 3 1 (by decide)
  simp [e3,f3,g3] at f4
  have g4 := r 3 2 (by decide)
  simp [f3,g3] at g4
  have f5 := r 4 1 (by decide)
  simp [e4,f4] at f5
  have g5 := r 4 2 (by decide)
  simp [f4,g4] at g5
  have f6 := r 5 1 (by decide)
  simp [e5,f5,g5] at f6
  have q := r 6 0 (by decide)
  simp [c6,e6,e7,f6] at q

/-- Predicted western colours, indexed from two ticks before birth. -/
def shape (d : Nat) : Nat → Bool
  | 0 | 1 => false
  | 2 => true
  | i+3 => !(shape d (i+2) && shape d (i+2-d))
termination_by i => i

def shift (X : Grid) (s : Nat) : Grid := fun i j => X (s+i) j

theorem shifted (r : Evol X) (s : Nat) : Evol (shift X s) := by
  intro i j hj
  exact r (s+i) j hj

/-- If the eastern word begins d ticks earlier, its black at i-d dictates
the western colour at i+1. An interior white has to be followed by black. -/
theorem prefixShape (r : Evol X) {s d : Nat}
    (h : Copies X (s+2) b n) (hd : d ≤ 2) (ha : b+d = s+2) :
    ∀ i, i ≤ n+1 → shift X s i 0 = shape d i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    unfold shift
    match i with
    | 0 =>
      rw [shape]
      exact h.west.before s (by omega) (by omega)
    | 1 =>
      rw [shape]
      exact h.west.before (s+1) (by omega) (by omega)
    | 2 =>
      rw [shape]
      exact h.west.born
    | i+3 =>
      have t : s+(i+2) = s+2+i := by omega
      have u : s+(i+3) = s+2+(i+1) := by omega
      have v : s+(i+2-d) = b+i := by omega
      have one : X (s+(i+2)) 0 = shape d (i+2) := ih _ (by omega) (by omega)
      have two : X (s+(i+2-d)) 0 = shape d (i+2-d) := ih _ (by omega) (by omega)
      rw [shape, ← one, ← two, t, u, v]
      cases ci : X (s+2+i) 0 with
      | false => exact h.west.noGap i (by omega) ci
      | true =>
        have east := h.same i (by omega)
        have next := h.same (i+1) (by omega)
        rw [← Nat.add_assoc b, r (b+i) 0 (by decide), ← east, ci] at next
        simp [next]

theorem eastShape (r : Evol X) {s d : Nat}
    (h : Copies X (s+2) b n) (hd : d ≤ 2) (ha : b+d = s+2)
    (i : Nat) (hi : i+d ≤ n+1) : shift X s i 1 = shape d (i+d) := by
  rw [← prefixShape r h hd ha _ hi]
  unfold shift
  by_cases hz : 2 ≤ i+d
  · rw [show s+i = b+(i+d-2) by omega, show s+(i+d) = s+2+(i+d-2) by omega]
    exact (h.same _ (by omega)).symm
  · rw [h.west.before (s+(i+d)) (by omega) (by omega)]
    exact h.east.before _ (by omega) (by omega)

theorem short (r : Evol X) {s d : Nat}
    (h : Copies X (s+2) b n) (hd : d ≤ 2) (ha : b+d = s+2) :
    (d = 0 → n ≤ 2) ∧ (d = 1 → n ≤ 6) ∧ (d = 2 → n ≤ 8) := by
  have w := prefixShape r h hd ha
  have e := eastShape r h hd ha
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_cases len : n ≤ 2
    · exact len
    exfalso
    apply blockZero (shifted r s)
    all_goals first | rw [w _ (by omega)] | rw [e _ (by omega)]
    all_goals simp [shape]
  · rintro rfl
    by_cases len : n ≤ 6
    · exact len
    exfalso
    apply blockOne (shifted r s)
    all_goals first | rw [w _ (by omega)] | rw [e _ (by omega)]
    all_goals simp [shape]
  · rintro rfl
    by_cases len : n ≤ 8
    · exact len
    exfalso
    apply blockTwo (shifted r s)
    all_goals first | rw [w _ (by omega)] | rw [e _ (by omega)]
    all_goals simp [shape]

theorem predicted (r : Evol X) {s d : Nat}
    (h : Copies X (s+2) b n) (hd : d ≤ 2) (ha : b+d = s+2) :
    word X (s+2) n = word (fun i _ => shape d i) 2 n ∧ shape d (n+1) = false := by
  have p := prefixShape r h hd ha
  have hn := h.west.length
  constructor
  · suffices ∀ m, m ≤ n → word X (s+2) m = word (fun i _ => shape d i) 2 m from
      this n (by omega)
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro hm
      have q := p (2+m) (by omega)
      unfold shift at q
      rw [← Nat.add_assoc] at q
      rw [word, word, ih (by omega), q]
  · rw [← p (n+1) (by omega)]
    unfold shift
    rw [show s+(n+1) = s+2+(n-1) by omega]
    exact h.west.ends

def Six (a b n : Nat) (w : List Bool) : Prop :=
    (b = a ∧ n = 2 ∧ w = [true,false]) ∨
    (a = b+1 ∧ n = 3 ∧ w = [true,true,false]) ∨
    (a = b+1 ∧ n = 6 ∧ w = [true,true,false,true,true,false]) ∨
    (a = b+2 ∧ n = 4 ∧ w = [true,true,true,false]) ∨
    (a = b+2 ∧ n = 6 ∧ w = [true,true,true,false,true,false]) ∨
    (a = b+2 ∧ n = 8 ∧ w = [true,true,true,false,true,false,true,false])

theorem sixEarly (r : Evol X) {s d : Nat}
    (h : Copies X (s+2) b n) (hd : d ≤ 2) (ha : b+d = s+2) :
    Six (s+2) b n (word X (s+2) n) := by
  obtain ⟨p,q⟩ := predicted r h hd ha
  obtain ⟨u,v,w⟩ := short r h hd ha
  have hn := h.west.length
  rw [p]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · have : n = 2 := by omega
    subst n
    exact .inl ⟨by omega, rfl, by simp [word,shape]⟩
  · have k := v rfl
    have : n = 3 ∨ n = 6 := by
      have h2 : n ≠ 2 := by rintro rfl; simp [shape] at q
      have h4 : n ≠ 4 := by rintro rfl; simp [shape] at q
      have h5 : n ≠ 5 := by rintro rfl; simp [shape] at q
      omega
    rcases this with rfl | rfl
    · exact .inr (.inl ⟨ha.symm, rfl, by simp [word,shape]⟩)
    · exact .inr (.inr (.inl ⟨ha.symm, rfl, by simp [word,shape]⟩))
  · have k := w rfl
    have : n = 4 ∨ n = 6 ∨ n = 8 := by
      have h2 : n ≠ 2 := by rintro rfl; simp [shape] at q
      have h3 : n ≠ 3 := by rintro rfl; simp [shape] at q
      have h5 : n ≠ 5 := by rintro rfl; simp [shape] at q
      have h7 : n ≠ 7 := by rintro rfl; simp [shape] at q
      omega
    right; right; right
    rcases this with rfl | rfl | rfl
    · exact .inl ⟨ha.symm, rfl, by simp [word,shape]⟩
    · exact .inr (.inl ⟨ha.symm, rfl, by simp [word,shape]⟩)
    · exact .inr (.inr ⟨ha.symm, rfl, by simp [word,shape]⟩)

/-- All identical complete words with neighbouring start times at distance
at most two are on a six-item list, provided the western birth is at least
two ticks after the initial row. The eastern birth may be earlier. -/
theorem six (r : Evol X) (h : Copies X a b n)
    (late : 2 ≤ a) (near : a ≤ b+2) (near' : b ≤ a+2) :
    Six a b n (word X a n) := by
  rcases (show b = a+1 ∨ b = a+2 ∨ b ≤ a by omega) with rfl | rfl | he
  · exact (noEastOne r h).elim
  · exact (noEastTwo r h).elim
  obtain ⟨s, rfl⟩ : ∃ s, a = s+2 := ⟨a-2, by omega⟩
  exact sixEarly (d:=s+2-b) r h (by omega) (by omega)

end EventCopies

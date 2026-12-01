import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
import Ruliology.CellularAutomata.Rule30Prize

/- The height of a closed all-white light cone, and the extra tick that
distinguishes a centred maximal gap from a subinterval of a longer gap. -/
namespace Rule30TriangleGeometry

open Ruliology.CellularAutomata Rule30Realization

abbrev Row := Int → Bool

def Band (x : Row) (t : Nat) (j : Int) (r : Nat) : Prop :=
  ∀ p : Int, j - r ≤ p → p ≤ j + r → evol x t p = false

def East (x : Row) (t : Nat) (j : Int) (r : Nat) : Prop :=
  ∀ p : Int, j ≤ p → p ≤ j + r → evol x t p = false

def Whites (x : Row) (t : Nat) (j : Int) (r : Nat) : Prop :=
  ∀ i : Nat, i ≤ r → evol x (t+i) j = false

private theorem local_step (x : Row) (t : Nat) (p : Int) :
    evol x (t+1) p = xor (evol x t (p-1)) (evol x t p || evol x t (p+1)) := rfl

theorem shrink {x : Row} {t : Nat} {j : Int} {r : Nat}
    (h : Band x t j (r+1)) : Band x (t+1) j r := by
  intro p lo hi
  simp [local_step, h (p-1) (by omega) (by omega), h p (by omega) (by omega),
    h (p+1) (by omega) (by omega)]

/-- Knowing the next r+1 centre colours and r eastern cells suffices to
recognise a white base of width 2r+1. -/
theorem band_iff (x : Row) (t : Nat) (j : Int) (r : Nat) :
    Band x t j r ↔ Whites x t j r ∧ East x t j r := by
  induction r generalizing t with
  | zero =>
    constructor
    · intro h
      exact ⟨fun i hi => by
          obtain rfl : i = 0 := by omega
          exact h j (by omega) (by omega),
        fun p hl hr => h _ (by omega) hr⟩
    · rintro ⟨_,e⟩ p hl hr; exact e _ (by omega) hr
  | succ r ih =>
    constructor
    · intro h
      refine ⟨?_, fun p lo hi => h _ (by omega) hi⟩
      have later := ((ih (t+1)).mp (shrink h)).1
      intro i hi
      cases i with
      | zero => exact h _ (by omega) (by omega)
      | succ i =>
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using later i (by omega)
    · rintro ⟨v,e⟩
      have now := (ih t).mpr ⟨fun i hi => v i (by omega),fun p hl hr => e p hl (by omega)⟩
      have after : Band x (t+1) j r := by
        apply (ih (t+1)).mpr
        constructor
        · intro i hi
          simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using v (i+1) (by omega)
        · intro p lo hi
          by_cases eq : p=j
          · subst p; exact v 1 (by omega)
          · simp [local_step,e (p-1) (by omega) (by omega),e p lo (by omega),
              e (p+1) (by omega) (by omega)]
      intro p lo hi
      by_cases mid : j ≤ p
      · exact e p mid hi
      by_cases inside : j-r ≤ p
      · exact now p inside (by omega)
      have w := after (p+1) (by omega) (by omega)
      have right : evol x t (p+1+1)=false := by
        by_cases m : j ≤ p+1+1
        · exact e _ m (by omega)
        · exact now _ (by omega) (by omega)
      rw [local_step,now (p+1) (by omega) (by omega),right] at w
      simpa using w

/-- At the first tick after a white cone reaches its tip, its centre sees
exactly the XOR of the two cells flanking its original base. -/
theorem after_tip {x : Row} {t : Nat} {j : Int} {r : Nat} (h : Band x t j r) :
    evol x (t+r+1) j = xor (evol x t (j-r-1)) (evol x t (j+r+1)) := by
  induction r generalizing t with
  | zero =>
    simp [local_step,h j (by omega) (by omega)]
  | succ r ih =>
    have w := ih (shrink h)
    have L : evol x (t+1) (j-r-1) = evol x t (j-(r+1:Nat)-1) := by
      rw [local_step,h (j-r-1) (by omega) (by omega),h (j-r-1+1) (by omega) (by omega)]
      simp
      congr 2 <;> omega
    have R : evol x (t+1) (j+r+1) = evol x t (j+(r+1:Nat)+1) := by
      rw [local_step,h (j+r+1-1) (by omega) (by omega),h (j+r+1) (by omega) (by omega)]
      simp
      congr 2 <;> omega
    rw [L,R] at w
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using w

def Bracket (x : Row) (t : Nat) (j : Int) (r : Nat) : Prop :=
  Band x t j r ∧ evol x t (j-r-1)=true ∧ evol x t (j+r+1)=true

/-- A black-bounded gap with midpoint j is equivalent to the eastern
boundary at distance r+1 and a white centre for r+2 ticks. -/
theorem bracket_iff (x : Row) (t : Nat) (j : Int) (r : Nat) :
    Bracket x t j r ↔ Whites x t j (r+1) ∧ East x t j r ∧ evol x t (j+r+1)=true := by
  constructor
  · rintro ⟨h,l,b⟩
    obtain ⟨v,e⟩ := (band_iff x t j r).mp h
    refine ⟨?_,e,b⟩
    intro i hi
    by_cases le : i≤r
    · exact v i le
    · have same : i=r+1 := by omega
      subst i
      simpa [Nat.add_assoc,l,b] using after_tip h
  · rintro ⟨v,e,b⟩
    have h := (band_iff x t j r).mpr ⟨fun i hi => v i (by omega),e⟩
    refine ⟨h,?_,b⟩
    have tip := after_tip h
    have white := v (r+1) (by omega)
    rw [←Nat.add_assoc] at white
    rw [white,b] at tip
    cases q : evol x t (j-r-1) <;> simp_all

/-- Every white interval has exactly two types of parent over its interior.
All parent cells from A-1 through B-1 equal the OR of the two eastern
terminal bits. -/
theorem white_preimage (x : Row) (t : Nat) (A B : Int)
    (h : ∀ p, A ≤ p → p ≤ B → evol x (t+1) p = false) :
    ∀ q, A-1 ≤ q → q ≤ B-1 →
      evol x t q = (evol x t B || evol x t (B+1)) := by
  let f := evol x t
  have readLeft (p : Int) (l : A≤p) (u : p≤B) : f (p-1) = (f p || f (p+1)) := by
    have e := h p l u
    rw [local_step] at e
    change xor (f (p-1)) (f p || f (p+1)) = false at e
    simpa using e
  have inv (d : Nat) (bound : A≤B-d) :
      (f (B-d) || f (B-d+1)) = (f B || f (B+1)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have old := ih (by omega)
      rw [←old]
      have eq := readLeft (B-d) (by omega) (by omega)
      rw [show B-((d+1:Nat):Int)=B-d-1 by omega,show B-d-1+1=B-d by omega,eq]
      cases f (B-d) <;> cases f (B-d+1) <;> rfl
  intro q l u
  let d := (B-(q+1)).toNat
  have id : B-d=q+1 := by dsimp [d]; omega
  have eq := inv d (by omega)
  rw [id] at eq
  exact (show f q = (f (q+1) || f (q+1+1)) by
    simpa using readLeft (q+1) (by omega) (by omega)).trans eq

/-- During a continuing white run every nontrivial centred white base is
the contraction of the one-cell-larger base on the previous row. -/
theorem ancestry {x : Row} {t : Nat} {j : Int} {r : Nat} (hr : 0<r) :
    Band x t j (r+1) ↔ evol x t j = false ∧ Band x (t+1) j r := by
  constructor
  · intro w; exact ⟨w j (by omega) (by omega),shrink w⟩
  · rintro ⟨w,next⟩
    have pre := white_preimage x t (j-r) (j+r) next
    have both := pre j (by omega) (by omega)
    rw [w] at both
    have right : evol x t (j+r) = false ∧ evol x t (j+r+1) = false := by
      exact Bool.or_eq_false_iff.mp both.symm
    intro p l u
    by_cases far : p≤j+r-1
    · exact (pre p (by omega) far).trans both.symm
    · rcases (show p=j+r ∨ p=j+r+1 by omega) with h | h <;> subst p
      · exact right.1
      · exact right.2

/-- Every nontrivial triangle in a white run is born at its first tick.
A radius r base k ticks later is equivalent to a radius r+k base at onset. -/
theorem stack (x : Row) (a : Nat) (j : Int) (r k : Nat) (hr : 0<r)
    (v : Whites x a j k) :
    Band x (a+k) j r ↔ Band x a j (r+k) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have prev : Whites x a j k := fun i hi => v i (by omega)
    have e := v k (by omega)
    have peel : Band x (a+k+1) j r ↔ Band x (a+k) j (r+1) := by
      rw [ancestry hr]; simp [e]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      peel.trans (ih (r+1) (by omega) prev)

private theorem flanks {x : Row} {t : Nat} {j : Int} {r : Nat} (w : Band x t j (r+1)) :
    evol x (t+1) (j-r-1)=evol x t (j-(r+1:Nat)-1) ∧
    evol x (t+1) (j+r+1)=evol x t (j+(r+1:Nat)+1) := by
  constructor
  · rw [local_step,w (j-r-1) (by omega) (by omega),w (j-r-1+1) (by omega) (by omega)]
    simp
    congr 2 <;> omega
  · rw [local_step,w (j+r+1-1) (by omega) (by omega),w (j+r+1) (by omega) (by omega)]
    simp
    congr 2 <;> omega

private theorem bracket_ancestry {x : Row} {t : Nat} {j : Int} {r : Nat} (hr : 0<r)
    (c : evol x t j = false) : Bracket x (t+1) j r ↔ Bracket x t j (r+1) := by
  constructor
  · rintro ⟨band,l,h⟩
    have w := (ancestry hr).mpr ⟨c,band⟩
    exact ⟨w,(flanks w).1.symm.trans l,(flanks w).2.symm.trans h⟩
  · rintro ⟨w,l,h⟩
    exact ⟨shrink w,(flanks w).1.trans l,(flanks w).2.trans h⟩

theorem bracket_stack (x : Row) (a : Nat) (j : Int) (r k : Nat) (hr : 0<r)
    (v : Whites x a j k) :
    Bracket x (a+k) j r ↔ Bracket x a j (r+k) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have prev : Whites x a j k := fun i hi => v i (by omega)
    have peel := bracket_ancestry hr (v k (by omega))
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      peel.trans (ih (r+1) (by omega) prev)

/-- During a complete white run, the closed cones and the geometrically
centred maximal gaps have different calendars. L is the run length, E the
onset's consecutive whites strictly east of j. -/
theorem run_profile (x : Row) (a : Nat) (j : Int) (L E r k : Nat)
    (w : ∀ i, i<L → evol x (a+i) j=false) (b : evol x (a+L) j=true)
    (east : East x a j E) (edge : evol x a (j+E+1)=true) (hr : 0<r) (hk : k<L) :
    (Band x (a+k) j r ↔ k+r<L ∧ k+r≤E) ∧
    (Bracket x (a+k) j r ↔ k+r=E ∧ E+1<L) := by
  have v : Whites x a j k := fun i hi => w i (by omega)
  have run (m : Nat) : Whites x a j m ↔ m<L := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      exact Bool.false_ne_true ((h L (by omega)).symm.trans b)
    · exact fun lt i hi => w i (by omega)
  have clear (m : Nat) : East x a j m ↔ m≤E := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      exact Bool.false_ne_true ((h (j+E+1) (by omega) (by omega)).symm.trans edge)
    · exact fun le p l u => east p l (by omega)
  constructor
  · rw [stack x a j r k hr v,band_iff,run,clear,Nat.add_comm r k]
  · rw [bracket_stack x a j r k hr v,bracket_iff,run,clear,Nat.add_comm r k]
    constructor
    · rintro ⟨lt,le,black⟩
      have eq : k+r=E := by
        apply Classical.byContradiction
        intro ne
        exact Bool.false_ne_true ((east _ (by omega) (by omega)).symm.trans black)
      exact ⟨eq,by omega⟩
    · rintro ⟨eq,lt⟩; rw [eq]; exact ⟨lt,Nat.le_refl _,edge⟩

/-- Any prescribed centre clock starting white can be realized with any
specified eastern clearance at that tick. These are unrestricted starts. -/
theorem free_clearance (c : Nat → Bool) (white : c 0=false) (E : Nat) :
    ∃ x : Row, (∀ t,evol x t 0=c t) ∧ East x 0 0 E ∧ evol x 0 ((E:Int)+1)=true := by
  let R : Row := fun p => decide (p = (E:Int)+1)
  have right := (realize R c).1
  have trace := (realize R c).2
  refine ⟨conf R c,trace,?_,?_⟩
  · intro p hl hr
    by_cases origin : p=0
    · subst p; exact (trace 0).trans white
    · change conf R c p = false
      rw [right p (by omega)]
      simp [R,show p ≠ (E:Int)+1 by omega]
  · change conf R c ((E:Int)+1) = true
    rw [right _ (by omega)]; simp [R]

open Rule30EtherThree Rule30Jen

private theorem letter001 (k : Nat) : wordAt3 w001 k = decide (k%3=2) := by
  unfold wordAt3 w001
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e | e | e <;> simp [e]

/-- The 001 period has an exactly periodic calendar for positive cones:
the only radius is one, at every first white phase. No positive black-bounded
gap can be centred there. -/
theorem calendar_001 (T : Nat) (clock : ∀ t, T≤t → cell t 0=wordAt3 w001 (t-T)) :
    ∃ U, T≤U ∧ ∀ t, U≤t → ∀ r, 0<r →
      (Band seed t 0 r ↔ r=1 ∧ (t-T)%3=0) ∧ ¬Bracket seed t 0 r := by
  obtain ⟨U,le,sk⟩ := skeleton_001 T clock
  refine ⟨U,le,?_⟩
  intro t ht r hr
  have bit (i : Nat) : evol seed (t+i) 0 = decide ((t+i-T)%3=2) := by
    rw [evol_seed,clock _ (by omega),letter001]
  have short (m : Nat) (h : Whites seed t 0 m) :
      (t-T)%3=0 ∧ m=1 ∨ m=0 := by
    have h0 := h 0 (by omega)
    rw [bit] at h0
    by_cases z : m=0
    · exact Or.inr z
    have h1 := h 1 (by omega)
    rw [bit] at h1
    simp only [decide_eq_false_iff_not] at h0 h1
    have ph : (t-T)%3=0 := by omega
    refine Or.inl ⟨ph,?_⟩
    by_cases two : 2≤m
    · have h2 := h 2 two
      rw [bit] at h2
      simp only [decide_eq_false_iff_not] at h2
      omega
    · omega
  constructor
  · rw [band_iff]
    constructor
    · rintro ⟨h,_⟩
      have p := short r h
      omega
    · rintro ⟨rfl,ph⟩
      refine ⟨?_,?_⟩
      · intro i hi; rw [bit]; simp only [decide_eq_false_iff_not]; omega
      · intro p hl hh
        rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
        · have eq := bit 0; simpa [ph] using eq
        · rw [evol_seed]; exact sk t ht ph
  · intro h
    have small := short _ ((bracket_iff ..).mp h).1
    omega

end Rule30TriangleGeometry

module
public import TwoTicks

/-! A positive, conditional certificate theorem. The finite state tables and their
    seed memberships are checked outside Lean. All coordinates are physical, west
    to east. A strip move supplies a row only on its own interval. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Lift
open Rule30Jen Rule30Realization Rule30TwoTicks

abbrev Row := Int → Bool
abbrev Stream := Nat → Bool

def agree (x y : Row) (a b : Int) := ∀ i, a ≤ i → i ≤ b → x i = y i

def isolated (x y : Row) (i : Int) : Prop :=
  ¬(x i = true ∧ x (i+1) = true ∧ y i = true ∧ y (i+1) = true)

-- Local count and dipole, using indices from the left end of the strip.
def sums (y : Row) (a : Int) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => let r := sums y a n
           let v := (y (a+n)).toNat
           (r.1+v,r.2+n*v)

theorem same_sums {y z : Row} {a b : Int} (h : agree y z a b)
    (n : Nat) (hn : a+n ≤ b+1) : sums y a n = sums z a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sums, ih (by omega), h (a+n) (by omega) (by omega)]

structure Move (x y : Row) (a b : Int) : Prop where
  pin : y b = true
  seam : x (a-1) = true → x a = true → y a = false
  whites : ∀ i, a ≤ i → i ≤ b → x i = false → y i = evol x 1 i
  inside : ∀ i, a ≤ i → i < b → isolated x y i
  price : sums y a (b-a+1).toNat = sums (evol x 1) a (b-a+1).toNat

def passes (x y : Row) :=
  Legal x y ∧
  (∀ i, i < -34 ∨ 13 < i → y i = evol x 1 i) ∧
  sums y (-34) 22 = sums (evol x 1) (-34) 22 ∧
  sums y (-12) 26 = sums (evol x 1) (-12) 26

theorem transport {x y z : Row} {a b : Int} (h : Move x y a b) (hab : a ≤ b)
    (he : agree z y a b) : Move x z a b := by
  refine ⟨(he b hab (by omega)).trans h.pin, fun l r =>
    (he a (by omega) hab).trans (h.seam l r), fun i l r w =>
    (he i l r).trans (h.whites i l r w), ?_, ?_⟩
  · intro i l r
    unfold isolated
    rw [he i l (by omega), he (i+1) (by omega) (by omega)]
    exact h.inside i l r
  · exact (same_sums he _ (by omega)).trans h.price

theorem join {x u v : Row} (hu : Move x u (-34) (-13))
    (hv : Move x v (-12) 13) :
    ∃ y, passes x y ∧ agree y u (-34) (-13) ∧ agree y v (-12) 13 := by
  let y : Row := fun i => if i < -34 ∨ 13 < i then evol x 1 i
                           else if i ≤ -13 then u i else v i
  have away : ∀ i, i < -34 ∨ 13 < i → y i = evol x 1 i := by
    intro i h
    simp [y,h]
  have a : agree y u (-34) (-13) := by
    intro i l r
    unfold y
    split
    · omega
    simp
  have b : agree y v (-12) 13 := by
    intro i l r
    unfold y
    split
    · omega
    simp [show ¬i ≤ -13 by omega]
  have w := transport hu (by decide) a
  have e := transport hv (by decide) b
  refine ⟨y, ⟨⟨?_,?_⟩,away,w.price,e.price⟩,a,b⟩
  · intro i hi
    by_cases o : i < -34 ∨ 13 < i
    · exact away i o
    by_cases l : i ≤ -13
    · exact w.whites i (by omega) l hi
    exact e.whites i (by omega) (by omega) hi
  · intro i
    by_cases o : i < -35 ∨ 13 ≤ i
    · intro bad
      have h := away (i+1) (by omega)
      have t := bad.2.1
      have s := bad.2.2
      simp [evol,rule, bad.1,bad.2.1] at h
      simp [s] at h
    by_cases l : i = -35
    · subst i
      intro bad
      exact Bool.false_ne_true ((w.seam bad.1 bad.2.1).symm.trans bad.2.2.2)
    by_cases r : i = -13
    · subst i
      intro bad
      exact Bool.false_ne_true ((e.seam bad.1 bad.2.1).symm.trans bad.2.2.2)
    by_cases c : i < -13
    · exact w.inside i (by omega) c
    exact e.inside i (by omega) (by omega)

-- A promise concerns the six NEXT outputs. The suffix at the next step
-- contains five old letters and the newly supplied sixth.
def six (s : Stream) : Fin 6 → Bool := fun j => s j.val
def tail (s : Stream) : Stream := fun j => s (j+1)

def West (P : Row → Prop) :=
  ∀ x, P x → ∃ u, Move x u (-34) (-13) ∧ ∀ z, agree z u (-34) (-13) → P z

def East (Q : Row → (Fin 6 → Bool) → Prop) :=
  ∀ (x : Row) (s : Stream), x (-13) = true → Q x (six s) →
    ∃ v, Move x v (-12) 13 ∧ v 0 = s 0 ∧ ∀ z, agree z v (-12) 13 → Q z (six (tail s))

theorem arbitrary_tail {P : Row → Prop} {Q : Row → (Fin 6 → Bool) → Prop}
    (hw : West P) (he : East Q) (x : Row) (s : Stream)
    (p : P x) (b : x (-13) = true) (q : Q x (six s)) :
    ∃ rows : Nat → Row, rows 0 = x ∧ ∀ n,
      passes (rows n) (rows (n+1)) ∧ rows (n+1) 0 = s n := by
  let I (n : Nat) (u : Row) := P u ∧ u (-13) = true ∧ Q u (six (fun j => s (n+j)))
  have go (n : Nat) (u : {u // I n u}) :
      ∃ v : {v // I (n+1) v}, passes u.val v.val ∧ v.val 0 = s n := by
    let a := fun j => s (n+j)
    obtain ⟨w,h,m⟩ := hw _ u.property.1
    obtain ⟨e,k,g,r⟩ := he _ a u.property.2.1 u.property.2.2
    obtain ⟨v,t,c,d⟩ := join h k
    have z : tail a = fun j => s (n+1+j) := by
      funext j
      unfold tail a
      rw [show n+(j+1)=n+1+j by omega]
    have hq := r v d
    rw [z] at hq
    exact ⟨⟨v,m v c,(c (-13) (by decide) (by decide)).trans h.pin,hq⟩,
      t,(d 0 (by decide) (by decide)).trans g⟩
  have h0 : I 0 x := ⟨p,b,by simpa [six] using q⟩
  let path : (n : Nat) → {u // I n u} :=
    Nat.rec ⟨x,h0⟩ (fun n u => Classical.choose (go n u))
  exact ⟨fun n => (path n).val,rfl,fun n => Classical.choose_spec (go n (path n))⟩

end Ruliology.CellularAutomata.Rule30Lift

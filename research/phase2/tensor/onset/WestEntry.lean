module
public import Ruliology.CellularAutomata.Rule30ControlledResponse

/-!
# The western pair at the last centre error

A black entry forces a change within two sites to the west. A white
entry has exactly one possible local exception. It can persist with
the entire strict west identical, for every prescribed future starting
white. The latter uses the kit's realization and controlled-response
aliases. The strict west in that construction can be infinite.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WestEntry
open Rule30Jen Rule30ControlledResponse Rule30Realization

abbrev Row := Int → Bool

private def next2 (d w c e f : Bool) :=
  rule (rule d w c) (rule w c e) (rule c e f)

private theorem table : ∀ d w c e f b g h : Bool,
    c ≠ b → rule w c e = rule w b g →
    next2 d w c e f = next2 d w b g h →
      rule w c e = false ∧ w = true ∧ next2 d w c e f = d ∧
      e = (!c) ∧ g = (!b) ∧ (c = true → f = false) ∧ (b = true → h = false) := by
  intro d w c e f b g h
  cases d <;> cases w <;> cases c <;> cases e <;> cases f <;>
    cases b <;> cases g <;> cases h <;> decide

/-- If the two western cells fail to distinguish opposite parents of
the same two next centres, the first child is white and the black
parent must have two whites on its right. -/
theorem exception {x y : Row} (opposite : x 0 ≠ y 0)
    (one : evol x 1 0 = evol y 1 0) (two : evol x 2 0 = evol y 2 0)
    (west : x (-1) = y (-1)) (far : x (-2) = y (-2)) :
    evol x 1 0 = false ∧ x (-1) = true ∧ evol x 2 0 = x (-2) ∧
    x 1 = (!x 0) ∧ y 1 = (!y 0) ∧ (x 0 = true → x 2 = false) ∧
    (y 0 = true → y 2 = false) := by
  change rule (x (-1)) (x 0) (x 1) = rule (y (-1)) (y 0) (y 1) at one
  change next2 (x (-2)) (x (-1)) (x 0) (x 1) (x 2) =
    next2 (y (-2)) (y (-1)) (y 0) (y 1) (y 2) at two
  rw [← west] at one two
  rw [← far] at two
  exact table _ _ _ _ _ _ _ _ opposite one two

/-- Changing only the centre and possibly the sites strictly outside
the two western cells and the first eastern cell cannot preserve both
next centre readings. -/
theorem edit {x y : Row} (opposite : x 0 ≠ y 0) (near : x (-1) = y (-1))
    (far : x (-2) = y (-2)) (east : x 1 = y 1) :
    evol x 1 0 ≠ evol y 1 0 ∨ evol x 2 0 ≠ evol y 2 0 := by
  by_cases a : evol x 1 0 = evol y 1 0
  · right
    intro b
    obtain ⟨_,_,_,i,j,_⟩ := exception opposite a b near far
    rw [i,j] at east
    apply opposite
    simpa using congrArg Bool.not east
  exact Or.inl a

/-- At a single-seed onset s+1, the exceptional pattern is necessary
for any return of the previous western pair at a positive multiple of p. -/
theorem onset {s p : Nat} (last : cell s 0 ≠ cell (s+p) 0)
    (clock : ∀ t, s < t → cell t 0 = cell (t+p) 0) (m : Nat)
    (near : cell s (-1) = cell (s+p*(m+1)) (-1))
    (far : cell s (-2) = cell (s+p*(m+1)) (-2)) :
    cell (s+1) 0 = false ∧ cell s (-1) = true ∧ cell (s+2) 0 = cell s (-2) ∧
    cell s 1 = (!cell s 0) ∧ cell (s+p*(m+1)) 1 = (!cell (s+p*(m+1)) 0) ∧
    (cell s 0 = true → cell s 2 = false) ∧
    (cell (s+p*(m+1)) 0 = true → cell (s+p*(m+1)) 2 = false) := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => last (by rw [h, Nat.add_zero])
  have repeats (t : Nat) (ht : s < t) (n : Nat) : cell t 0 = cell (t+p*n) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (clock _ (by omega))
  apply exception (x := cell s) (y := cell (s+p*(m+1))) _ _ _ near far
  · intro eq
    apply last
    rw [Nat.mul_succ,show s+(p*m+p) = s+p+p*m by omega] at eq
    exact eq.trans (repeats _ (by omega) m).symm
  · change cell (s+1) 0 = cell (s+p*(m+1)+1) 0
    rw [show s+p*(m+1)+1 = s+1+p*(m+1) by omega]
    exact repeats _ (by omega) _
  · change cell (s+2) 0 = cell (s+p*(m+1)+2) 0
    rw [show s+p*(m+1)+2 = s+2+p*(m+1) by omega]
    exact repeats _ (by omega) _

private theorem restart (x : Row) (t : Nat) :
    ∀ i, evol (evol x 2) t i = evol x (t+2) i := by
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    rw [evol, show t+1+2=t+2+1 by omega, evol, ih, ih, ih]

private theorem short :
    SameResponse (step false (step false (word [true,true])))
      (step false (step true (word []))) := by
  have a : step false (step false (word [true,true])) = word [true,false,true,true] := by
    funext k
    rcases k with _|_|_|_|k <;> rfl
  have b : step false (step true (word [])) = word [true,true] := by
    funext k
    rcases k with _|_|k <;> rfl
  rw [a,b]
  exact sameResponse_trans (tail_011_response [true]) (tail_101_response [])

/-- With any common strict west ending black, the two centre-including
tails 011 followed by zeros and 100 followed by zeros give identical
strict western histories and identical centres from tick one on. -/
theorem aliasPair {x y : Row} (west : ∀ i, i < 0 → x i = y i)
    (black : x (-1) = true) (xc : x 0 = false) (yc : y 0 = true)
    (xr : rightPart x = word [true,true]) (yr : rightPart y = word []) :
    ∀ t i, i ≤ 0 → evol x (t+1) i = evol y (t+1) i := by
  have xh : x 1 = true := congrFun xr 0
  have yh : y 1 = false := congrFun yr 0
  have yb := (west (-1) (by decide)).symm.trans black
  have X : evol x 1 0 = false := by
    change rule (x (-1)) (x 0) (x 1) = false
    rw [black,xc,xh]; rfl
  have Y : evol y 1 0 = false := by
    change rule (y (-1)) (y 0) (y 1) = false
    rw [yb,yc,yh]; rfl
  have first : ∀ i, i ≤ 0 → evol x 1 i = evol y 1 i := by
    intro i le
    by_cases h : i = 0
    · subst i; exact X.trans Y.symm
    by_cases j : i = -1
    · subst i
      change rule (x (-2)) (x (-1)) (x 0) = rule (y (-2)) (y (-1)) (y 0)
      rw [west (-2) (by decide), black,yb,xc,yc]; rfl
    change rule (x (i-1)) (x i) (x (i+1)) = rule (y (i-1)) (y i) (y (i+1))
    rw [west _ (by omega),west i (by omega),west (i+1) (by omega)]
  have e : evol x 1 1 = evol y 1 1 := by
    have yh2 : y 2 = false := congrFun yr 1
    change rule (x 0) (x 1) (x 2) = rule (y 0) (y 1) (y 2)
    rw [xc,xh,yc,yh,yh2]; rfl
  have second : ∀ i, i ≤ 0 → evol x 2 i = evol y 2 i := by
    intro i le
    change rule (evol x 1 (i-1)) (evol x 1 i) (evol x 1 (i+1)) =
      rule (evol y 1 (i-1)) (evol y 1 i) (evol y 1 (i+1))
    rw [first _ (by omega), first i le]
    by_cases h : i = 0
    · subst i; rw [show (0:Int)+1=1 by decide,e]
    rw [first (i+1) (by omega)]
  have r : SameResponse (rightPart (evol x 2)) (rightPart (evol y 2)) := by
    rw [rightPart_next,rightPart_next,rightPart_next,rightPart_next,X,Y]
    change SameResponse (step false (step (x 0) (rightPart x)))
      (step false (step (y 0) (rightPart y)))
    rw [xc,yc,xr,yr]
    exact short
  intro t i hi
  cases t with
  | zero => exact first i hi
  | succ t => simpa only [restart] using (feedback_left_equal second r t).1 i hi

/-- Every white-starting centre future admits both predecessors with
identical strict western data, even if every future west cell is read. -/
theorem invisible (c : Nat → Bool) (white : c 0 = false) :
    ∃ x y : Row, x 0 = false ∧ y 0 = true ∧
      rightPart x = word [true,true] ∧ rightPart y = word [] ∧
      (∀ i, i < 0 → x i = y i) ∧ (∀ t, evol x (t+1) 0 = c t) ∧
      (∀ t i, i ≤ 0 → evol x (t+1) i = evol y (t+1) i) := by
  let y := conf (fun _ => false) (prepend true c)
  have east : rightPart y = word [] := by
    funext k
    change y ((k:Int)+1) = _
    rw [show y ((k:Int)+1) = false from (realize (fun _ => false) (prepend true c)).1 _ (by omega)]
    cases k <;> rfl
  have trace (t) : evol y t 0 = prepend true c t :=
    (realize (fun _ => false) (prepend true c)).2 t
  have yc : y 0 = true := trace 0
  have yb : y (-1) = true := by
    have h : evol y 1 0 = false := (trace 1).trans white
    change rule (y (-1)) (y 0) (y 1) = false at h
    rw [yc] at h
    cases e : y (-1) <;> simp [e,rule] at h ⊢
  let x := splice (fun i => if i < 0 then y i else false) (word [true,true])
  have west : ∀ i, i < 0 → x i = y i := by
    intro i hi
    simp [x,splice,hi,show i≤0 by omega]
  have xc : x 0 = false := rfl
  have xr : rightPart x = word [true,true] := rightPart_splice _ _
  have agree := aliasPair west ((west _ (by decide)).trans yb) xc yc xr east
  exact ⟨x,y,xc,yc,xr,east,west,fun t => (agree t 0 (by decide)).trans (trace (t+1)),agree⟩

end Ruliology.CellularAutomata.Rule30WestEntry

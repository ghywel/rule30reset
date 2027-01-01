module

public import Columns

/-! The first disagreement with a background that is one cyclic word. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Fronts
open Rule30Jen Rule30Realization Rule30SuperluminalWaves Rule30TwoColumns

/-! ### Questions about the first cells of a row -/

/-- A decision read from finitely many first cells of a row: the first disagreement moves west from here on, or it
moves east for now. The number is a credit. -/
inductive Tree where
  | west (n : Nat)
  | east (n : Nat)
  | node (white black : Tree)

namespace Tree

/-- The leaf of the row `f`: is it a westward one, and its number. -/
def leaf : Tree → (Nat → Bool) → Bool × Nat
  | west n, _ => (true,n)
  | east n, _ => (false,n)
  | node a b, f => bif f 0 then b.leaf (fun n => f (n+1)) else a.leaf (fun n => f (n+1))

/-- Every leaf that a row beginning with `s` can have passes the test `p`. -/
def every (p : Bool → Nat → Bool) : Tree → List Bool → Bool
  | west n, _ => p true n
  | east n, _ => p false n
  | node a b, [] => a.every p [] && b.every p []
  | node a b, c::s => bif c then b.every p s else a.every p s

/-- The largest number of a westward leaf, or of an eastward one. -/
def most (c : Bool) : Tree → Nat
  | west n => bif c then n else 0
  | east n => bif c then 0 else n
  | node a b => max (a.most c) (b.most c)

/-- No leaf is a westward one. -/
def onward : Tree → Bool
  | west _ => false
  | east _ => true
  | node a b => a.onward && b.onward

/-- Every leaf is a westward one. -/
def westward : Tree → Bool
  | west _ => true
  | east _ => false
  | node a b => a.westward && b.westward

end Tree

/-- The row `f` begins with `s`. -/
private def Begins : List Bool → (Nat → Bool) → Prop
  | [], _ => True
  | b::s, f => f 0 = b ∧ Begins s (fun n => f (n+1))

private theorem every_ok {p : Bool → Nat → Bool} (t : Tree) {s : List Bool} {f : Nat → Bool} (h : Begins s f)
    (r : t.every p s = true) : p (t.leaf f).1 (t.leaf f).2 = true := by
  induction t generalizing s f with
  | west n => cases s <;> exact r
  | east n => cases s <;> exact r
  | node a b iha ihb =>
    cases s with
    | nil =>
      have r : (a.every p [] && b.every p []) = true := r
      rw [Bool.and_eq_true] at r
      unfold Tree.leaf
      cases f 0
      · exact iha (s := []) trivial r.1
      · exact ihb (s := []) trivial r.2
    | cons c s =>
      obtain ⟨e,h⟩ := h
      unfold Tree.every at r
      unfold Tree.leaf
      rw [e]
      cases c
      · exact iha h r
      · exact ihb h r

private theorem leaf_le (t : Tree) (f : Nat → Bool) : (t.leaf f).2 ≤ t.most (t.leaf f).1 := by
  induction t generalizing f with
  | west n => exact Nat.le_refl _
  | east n => exact Nat.le_refl _
  | node a b iha ihb =>
    have u := iha (fun n => f (n+1))
    have v := ihb (fun n => f (n+1))
    unfold Tree.leaf Tree.most
    cases f 0 <;> simp only [Bool.cond_true,Bool.cond_false] <;> omega

private theorem onward_ok (t : Tree) (f : Nat → Bool) (h : t.onward = true) : (t.leaf f).1 = false := by
  induction t generalizing f with
  | west n => exact Bool.noConfusion h
  | east n => rfl
  | node a b iha ihb =>
    have h : (a.onward && b.onward) = true := h
    rw [Bool.and_eq_true] at h
    unfold Tree.leaf
    cases f 0
    · exact iha _ h.1
    · exact ihb _ h.2

private theorem westward_ok (t : Tree) (f : Nat → Bool) (h : t.westward = true) : (t.leaf f).1 = true := by
  induction t generalizing f with
  | west n => rfl
  | east n => exact Bool.noConfusion h
  | node a b iha ihb =>
    have h : (a.westward && b.westward) = true := h
    rw [Bool.and_eq_true] at h
    unfold Tree.leaf
    cases f 0
    · exact iha _ h.1
    · exact ihb _ h.2

private theorem begins_snoc {s : List Bool} {f : Nat → Bool} (h : Begins s f) :
    Begins (s++[f s.length]) f := by
  induction s generalizing f with
  | nil => exact ⟨rfl,trivial⟩
  | cons b s ih => exact ⟨h.1,ih h.2⟩

/-- The next row, from two cells fewer. -/
def fresh : List Bool → List Bool
  | a::b::c::s => rule a b c :: fresh (b::c::s)
  | _ => []

private theorem fresh_begins {s : List Bool} {f : Nat → Bool} (h : Begins s f) :
    Begins (fresh s) (fun n => rule (f n) (f (n+1)) (f (n+2))) := by
  induction s generalizing f with
  | nil => trivial
  | cons a s ih =>
    match s with
    | [] => trivial
    | [_] => trivial
    | b::c::s =>
      refine ⟨?_,ih h.2⟩
      obtain ⟨u,v,w,_⟩ := h
      show rule (f 0) (f 1) (f 2) = rule a b c
      rw [u]
      exact congr (congrArg _ v) w

/-! ### Backgrounds -/

/-- A background that is one cyclic word of `size` letters, packed in `word`. One cell west is `west` letters on,
and one tick is `tick` letters on. The rest is a certificate. At each place `table` decides from the cells to the east
whether the first disagreement moves east for now, by at least `lead` parts of a cell a tick, or west from here on, by
at least one part. A cell has `unit` parts, and the numbers in the table say how far it may fall behind. -/
structure Wheel where
  size : Nat
  word : Nat
  west : Nat
  tick : Nat
  unit : Nat
  lead : Nat
  table : List Tree

namespace Wheel
variable (w : Wheel)

def bit (k : Nat) : Bool := w.word.testBit k
def left (k : Nat) : Nat := (k+w.west)%w.size
def right (k : Nat) : Nat := (k+(w.size-w.west))%w.size
def later (k : Nat) : Nat := (k+w.tick)%w.size
def tree (k : Nat) : Tree := w.table.getD k (.west 0)

/-- Pass the cells that agree with the background from place `k` on. -/
def seek (k j : Nat) : List Bool → Option (Nat × Nat × List Bool)
  | [] => none
  | c::s => bif c == w.bit k then seek (w.right k) (j+1) s else some (j,k,s)

/-- One tick of a first disagreement at place `k` with the cells `s` east of it: the next one stands `j-1` cells
further east, its place, and the cells known east of it. -/
def after (k : Nat) (s : List Bool) : Option (Nat × Nat × List Bool) :=
  w.seek (w.later (w.left k)) 0 (fresh (w.bit (w.left (w.left k)) :: w.bit (w.left k) :: (!w.bit k) :: s))

/-- A tick moves the first disagreement `j-1` cells east, from a leaf `(a,n)` to a leaf `(b,m)`. -/
def allows (a : Bool) (n j : Nat) (b : Bool) (m : Nat) : Bool :=
  bif a then b && decide (w.unit*j+m+1 ≤ w.unit+n) else b || decide (w.unit+w.lead+m ≤ w.unit*j+n)

def fits (k : Nat) (a : Bool) (n : Nat) (s : List Bool) : Bool :=
  match w.after k s with
  | none => false
  | some (j,k',z) => (w.tree k').every (w.allows a n j) z

/-- Read up to `m` further cells. -/
def read (k : Nat) (a : Bool) (n : Nat) : Nat → List Bool → Bool
  | 0, s => w.fits k a n s
  | m+1, s => w.fits k a n s || (read k a n m (s++[false]) && read k a n m (s++[true]))

def good (k : Nat) : Tree → List Bool → Bool
  | .west n, s => w.read k true n 24 s
  | .east n, s => w.read k false n 24 s
  | .node a b, s => good k a (s++[false]) && good k b (s++[true])

/-- The word is a history of the rule, and the table is right. -/
def sound : Bool :=
  decide (0 < w.size ∧ w.west ≤ w.size ∧ 0 < w.unit) && (List.range w.size).all fun k =>
    w.bit (w.later k) == rule (w.bit (w.left k)) (w.bit k) (w.bit (w.right k)) && w.good k (w.tree k) []

/-- The place of the cell `i` at tick `t`. -/
def place (o : Int) (t : Nat) (i : Int) : Nat := ((o+w.tick*t-w.west*i)%w.size).toNat

/-- The background, shifted by `o`. -/
def cell (o : Int) (t : Nat) (i : Int) : Bool := w.bit (w.place o t i)

variable {w} {o : Int}

private theorem shift {n : Nat} (h : 0 < n) (x : Int) (a : Nat) : ((x+a)%n).toNat = ((x%n).toNat+a)%n := by
  have p := Int.emod_nonneg x (show (n:Int) ≠ 0 by omega)
  have q := Int.emod_nonneg (x+a) (show (n:Int) ≠ 0 by omega)
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg q,Int.natCast_emod,Int.natCast_add,Int.toNat_of_nonneg p,Int.emod_add_emod]

theorem sound_size (h : w.sound = true) : 0 < w.size ∧ w.west ≤ w.size ∧ 0 < w.unit := by
  unfold sound at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem place_lt (h : w.sound = true) (t : Nat) (i : Int) : w.place o t i < w.size := by
  have p := (sound_size h).1
  have a := Int.emod_nonneg (o+w.tick*t-w.west*i) (show (w.size:Int) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos (o+w.tick*t-w.west*i) (show (0:Int) < w.size by omega)
  unfold place
  omega

theorem place_left (h : w.sound = true) (t : Nat) (i : Int) : w.place o t (i-1) = w.left (w.place o t i) := by
  unfold place left
  rw [← shift (sound_size h).1,Int.mul_sub,Int.mul_one]
  congr 2; omega

theorem place_right (h : w.sound = true) (t : Nat) (i : Int) : w.place o t (i+1) = w.right (w.place o t i) := by
  have le := (sound_size h).2.1
  unfold place right
  rw [← shift (sound_size h).1,Int.mul_add,Int.mul_one,Int.natCast_sub le]
  rw [show o+w.tick*t-w.west*i+((w.size:Int)-w.west) = o+w.tick*t-(w.west*i+w.west)+w.size by omega,
    Int.add_emod_right]

theorem place_later (h : w.sound = true) (t : Nat) (i : Int) : w.place o (t+1) i = w.later (w.place o t i) := by
  unfold place later
  rw [← shift (sound_size h).1,Int.natCast_add,Int.mul_add]
  congr 2; omega

private theorem at_place (h : w.sound = true) {k : Nat} (hk : k < w.size) :
    w.bit (w.later k) = rule (w.bit (w.left k)) (w.bit k) (w.bit (w.right k)) ∧ w.good k (w.tree k) [] = true := by
  unfold sound at h
  rw [Bool.and_eq_true,List.all_eq_true] at h
  have := h.2 k (List.mem_range.mpr hk)
  rwa [Bool.and_eq_true,beq_iff_eq] at this

theorem cell_next (h : w.sound = true) (t : Nat) (i : Int) :
    w.cell o (t+1) i = rule (w.cell o t (i-1)) (w.cell o t i) (w.cell o t (i+1)) := by
  unfold cell
  rw [place_later h,place_left h,place_right h]
  exact (at_place h (place_lt h t i)).1

theorem evol_cell (h : w.sound = true) (t : Nat) (i : Int) : evol (w.cell o 0) t i = w.cell o t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [cell_next h,← ih,← ih,← ih]; rfl

theorem cell_periodic (h : w.sound = true) : SpatiallyPeriodic (w.cell o 0) := by
  refine ⟨w.size,(sound_size h).1,fun i => ?_⟩
  unfold cell place
  rw [Int.mul_add,show o+w.tick*((0:Nat):Int)-(w.west*i+w.west*(w.size:Int)) =
    o+w.tick*((0:Nat):Int)-w.west*i-w.west*w.size by omega,Int.sub_mul_emod_self_right]

end Wheel

/-! ### One tick -/

/-- The first disagreement of two histories at tick `t` stands at `d`. -/
def First (x e : Nat → Int → Bool) (t : Nat) (d : Int) : Prop := (∀ i, i < d → x t i = e t i) ∧ x t d ≠ e t d

section
variable {w : Wheel} {o : Int} {y : Int → Bool}

private theorem next_cell (t : Nat) (i : Int) :
    evol y (t+1) i = rule (evol y t (i-1)) (evol y t i) (evol y t (i+1)) := rfl

private theorem cone (h : w.sound = true) {t : Nat} {d : Int} (left : ∀ i, i < d → evol y t i = w.cell o t i) :
    ∀ i, i < d-1 → evol y (t+1) i = w.cell o (t+1) i := by
  intro i hi
  rw [next_cell,w.cell_next h,left _ (by omega),left _ (by omega),left _ (by omega)]

private theorem seek_ok (h : w.sound = true) {t : Nat} {s : List Bool} {k j : Nat} {c : Int}
    (b : Begins s fun n => evol y t (c+n)) (hk : w.place o t c = k)
    (left : ∀ i, i < c → evol y t i = w.cell o t i) {j' k' : Nat} {z : List Bool}
    (r : w.seek k j s = some (j',k',z)) :
    ∃ m : Nat, j' = j+m ∧ First (evol y) (w.cell o) t (c+m) ∧ w.place o t (c+m) = k' ∧
      Begins z fun n => evol y t (c+m+1+n) := by
  induction s generalizing k j c with
  | nil => simp [Wheel.seek] at r
  | cons a s ih =>
    obtain ⟨e,b⟩ := b
    have e : evol y t c = a := by simpa using e
    have b : Begins s fun n => evol y t (c+1+n) := by
      refine cast (congrArg (Begins s) (funext fun n => ?_)) b
      show evol y t (c+((n+1:Nat):Int)) = evol y t (c+1+n)
      congr 1; omega
    unfold Wheel.seek at r
    by_cases same : a = w.bit k
    · rw [beq_iff_eq.mpr same,Bool.cond_true] at r
      obtain ⟨m,u,f,p,q⟩ := ih b (by rw [w.place_right h,hk]) (by
        intro i hi
        by_cases last : i = c
        · rw [last,e,same]; unfold Wheel.cell; rw [hk]
        · exact left i (by omega)) r
      have up : c+((m+1:Nat):Int) = c+1+m := by omega
      refine ⟨m+1,by omega,?_,?_,?_⟩
      · rw [up]; exact f
      · rw [up]; exact p
      · rw [up]; exact q
    · rw [beq_eq_false_iff_ne.mpr same,Bool.cond_false] at r
      have := Option.some.inj r
      obtain ⟨rfl,rfl,rfl⟩ : j = j' ∧ k = k' ∧ s = z := by simpa using this
      refine ⟨0,rfl,⟨?_,?_⟩,by simpa using hk,?_⟩
      · intro i hi; exact left i (by simpa using hi)
      · rw [Int.natCast_zero,Int.add_zero,e]; unfold Wheel.cell; rw [hk]; exact same
      · simpa using b

/-- The cells east of `d` at tick `t`. -/
private def beyond (y : Int → Bool) (t : Nat) (d : Int) : Nat → Bool := fun n => evol y t (d+1+n)

private theorem after_ok (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d)
    {s : List Bool} (b : Begins s (beyond y t d)) {j k' : Nat} {z : List Bool}
    (r : w.after (w.place o t d) s = some (j,k',z)) :
    First (evol y) (w.cell o) (t+1) (d-1+j) ∧ w.place o (t+1) (d-1+j) = k' ∧ Begins z (beyond y (t+1) (d-1+j)) := by
  have start : Begins (w.bit (w.left (w.left (w.place o t d))) :: w.bit (w.left (w.place o t d)) ::
      (!w.bit (w.place o t d)) :: s) fun n => evol y t (d-2+n) := by
    refine ⟨?_,?_,?_,?_⟩
    · show evol y t (d-2+(0:Nat)) = _
      rw [Int.natCast_zero,Int.add_zero,f.1 _ (by omega),show d-2 = d-1-1 by omega]
      unfold Wheel.cell; rw [w.place_left h,w.place_left h]
    · show evol y t (d-2+((0+1:Nat):Int)) = _
      rw [show d-2+((0+1:Nat):Int) = d-1 by omega,f.1 _ (by omega)]
      unfold Wheel.cell; rw [w.place_left h]
    · show evol y t (d-2+((0+1+1:Nat):Int)) = _
      rw [show d-2+((0+1+1:Nat):Int) = d by omega]
      have := f.2
      unfold Wheel.cell at this
      revert this
      cases evol y t d <;> cases w.bit (w.place o t d) <;> decide
    · refine cast (congrArg (Begins s) (funext fun n => ?_)) b
      show evol y t (d+1+n) = evol y t (d-2+((n+1+1+1:Nat):Int))
      congr 1; omega
  have row : Begins (fresh (w.bit (w.left (w.left (w.place o t d))) :: w.bit (w.left (w.place o t d)) ::
      (!w.bit (w.place o t d)) :: s)) fun n => evol y (t+1) (d-1+n) := by
    refine cast (congrArg (Begins _) (funext fun n => ?_)) (fresh_begins start)
    rw [next_cell]
    show rule (evol y t (d-2+n)) (evol y t (d-2+((n+1:Nat):Int))) (evol y t (d-2+((n+2:Nat):Int))) = _
    rw [show d-2+(n:Int) = d-1+n-1 by omega,show d-2+((n+1:Nat):Int) = d-1+n by omega,
      show d-2+((n+2:Nat):Int) = d-1+n+1 by omega]
  obtain ⟨m,u,g,p,q⟩ := seek_ok h row (by rw [w.place_later h,w.place_left h]) (cone h f.1) r
  obtain rfl : j = m := by omega
  exact ⟨g,p,q⟩

/-- The leaf of a first disagreement at `d`. -/
private def state (w : Wheel) (o : Int) (y : Int → Bool) (t : Nat) (d : Int) : Bool × Nat :=
  (w.tree (w.place o t d)).leaf (beyond y t d)

private def Moves (w : Wheel) (o : Int) (y : Int → Bool) (t : Nat) (d : Int) (a : Bool) (n : Nat) : Prop :=
  ∃ j : Nat, First (evol y) (w.cell o) (t+1) (d-1+j) ∧
    w.allows a n j (state w o y (t+1) (d-1+j)).1 (state w o y (t+1) (d-1+j)).2 = true

private theorem fits_ok (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d) {a : Bool}
    {n : Nat} {s : List Bool} (b : Begins s (beyond y t d)) (r : w.fits (w.place o t d) a n s = true) :
    Moves w o y t d a n := by
  unfold Wheel.fits at r
  cases e : w.after (w.place o t d) s with
  | none => rw [e] at r; exact Bool.noConfusion r
  | some q =>
    obtain ⟨j,k',z⟩ := q
    rw [e] at r
    have r : (w.tree k').every (w.allows a n j) z = true := r
    obtain ⟨g,p,c⟩ := after_ok h f b e
    refine ⟨j,g,?_⟩
    unfold state
    rw [p]
    exact every_ok _ c r

private theorem read_ok (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d) {a : Bool}
    {n m : Nat} {s : List Bool} (b : Begins s (beyond y t d)) (r : w.read (w.place o t d) a n m s = true) :
    Moves w o y t d a n := by
  induction m generalizing s with
  | zero => exact fits_ok h f b r
  | succ m ih =>
    unfold Wheel.read at r
    rw [Bool.or_eq_true,Bool.and_eq_true] at r
    rcases r with r|⟨u,v⟩
    · exact fits_ok h f b r
    · have g := begins_snoc b
      cases e : beyond y t d s.length with
      | false => rw [e] at g; exact ih g u
      | true => rw [e] at g; exact ih g v

private theorem good_ok (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d) {T : Tree}
    {s : List Bool} (b : Begins s (beyond y t d)) (r : w.good (w.place o t d) T s = true) :
    Moves w o y t d (T.leaf fun n => beyond y t d (s.length+n)).1 (T.leaf fun n => beyond y t d (s.length+n)).2 := by
  induction T generalizing s with
  | west n => exact read_ok h f b r
  | east n => exact read_ok h f b r
  | node u v ihu ihv =>
    unfold Wheel.good at r
    rw [Bool.and_eq_true] at r
    have g := begins_snoc b
    have shift (c : Bool) : (fun n => beyond y t d ((s++[c]).length+n)) =
        fun n => beyond y t d (s.length+(n+1)) := by
      funext n; congr 1; simp; omega
    show Moves w o y t d
      (bif beyond y t d (s.length+0) then v.leaf (fun n => beyond y t d (s.length+(n+1)))
        else u.leaf (fun n => beyond y t d (s.length+(n+1)))).1
      (bif beyond y t d (s.length+0) then v.leaf (fun n => beyond y t d (s.length+(n+1)))
        else u.leaf (fun n => beyond y t d (s.length+(n+1)))).2
    cases e : beyond y t d (s.length+0) with
    | false =>
      have e' : beyond y t d s.length = false := e
      rw [e'] at g
      have := ihu g r.1
      rwa [shift] at this
    | true =>
      have e' : beyond y t d s.length = true := e
      rw [e'] at g
      have := ihv g r.2
      rwa [shift] at this

private theorem step (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d) :
    Moves w o y t d (state w o y t d).1 (state w o y t d).2 := by
  have := good_ok h f (s := []) trivial (w.at_place h (w.place_lt h t d)).2
  have e : (fun n => beyond y t d (([] : List Bool).length+n)) = beyond y t d := by
    funext n; rw [List.length_nil,Nat.zero_add]
  rwa [e] at this

/-- How far a first disagreement may fall behind: on its way west, or on its way east. -/
def Wheel.slack (w : Wheel) (c : Bool) : Nat := (w.table.map (Tree.most c)).foldr max 0

private theorem slack_ok (t : Nat) (d : Int) : (state w o y t d).2 ≤ w.slack (state w o y t d).1 := by
  have main (c : Bool) : ∀ (l : List Tree) (k : Nat),
      (l.getD k (.west 0)).most c ≤ (l.map (Tree.most c)).foldr max 0 := by
    intro l
    induction l with
    | nil => intro k; cases c <;> simp [Tree.most]
    | cons a l ih =>
      intro k
      cases k with
      | zero => simp only [List.getD_cons_zero,List.map_cons,List.foldr_cons]; omega
      | succ k => have := ih k; simp only [List.getD_cons_succ,List.map_cons,List.foldr_cons]; omega
  exact Nat.le_trans (leaf_le _ _) (main _ _ _)

private theorem go_west (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d)
    (c : (state w o y t d).1 = true) (n : Nat) :
    ∃ e, First (evol y) (w.cell o) (t+n) e ∧ (state w o y (t+n) e).1 = true ∧
      w.unit*e+n+(state w o y (t+n) e).2 ≤ w.unit*d+(state w o y t d).2 := by
  induction n with
  | zero => exact ⟨d,f,c,by simp⟩
  | succ n ih =>
    obtain ⟨e,g,c',le⟩ := ih
    obtain ⟨j,g',r⟩ := step h g
    unfold Wheel.allows at r
    rw [c',Bool.cond_true,Bool.and_eq_true,decide_eq_true_eq] at r
    refine ⟨_,g',r.1,?_⟩
    have q : ((w.unit*j+(state w o y (t+n+1) (e-1+j)).2+1 : Nat) : Int) ≤
      ((w.unit+(state w o y (t+n) e).2 : Nat) : Int) := by exact_mod_cast r.2
    push_cast at q ⊢
    rw [show t+(n+1) = t+n+1 by omega,Int.mul_add,Int.mul_sub,Int.mul_one]
    omega

private theorem go_east (h : w.sound = true) {t : Nat} {d : Int} (f : First (evol y) (w.cell o) t d) (n : Nat) :
    (∃ s e, t ≤ s ∧ s ≤ t+n ∧ First (evol y) (w.cell o) s e ∧ (state w o y s e).1 = true) ∨
      ∃ e, First (evol y) (w.cell o) (t+n) e ∧
        w.unit*d+w.lead*n+(state w o y (t+n) e).2 ≤ w.unit*e+(state w o y t d).2 := by
  induction n with
  | zero => exact Or.inr ⟨d,f,by simp⟩
  | succ n ih =>
    rcases ih with ⟨s,e,a,b,r⟩|⟨e,g,le⟩
    · exact Or.inl ⟨s,e,a,by omega,r⟩
    · cases c : (state w o y (t+n) e).1 with
      | true => exact Or.inl ⟨t+n,e,by omega,by omega,g,c⟩
      | false =>
        obtain ⟨j,g',r⟩ := step h g
        unfold Wheel.allows at r
        rw [c,Bool.cond_false,Bool.or_eq_true,decide_eq_true_eq] at r
        rcases r with r|r
        · exact Or.inl ⟨t+n+1,_,by omega,by omega,g',r⟩
        · refine Or.inr ⟨_,g',?_⟩
          have q : ((w.unit+w.lead+(state w o y (t+n+1) (e-1+j)).2 : Nat) : Int) ≤
            ((w.unit*j+(state w o y (t+n) e).2 : Nat) : Int) := by exact_mod_cast r
          push_cast at q ⊢
          rw [show t+(n+1) = t+n+1 by omega,Int.mul_add (w.unit:Int),Int.mul_sub,Int.mul_one,Int.mul_add (w.lead:Int),
            Int.mul_one]
          omega

/-- The first disagreement moves west for good: at least one part of a cell a tick, up to the slack. -/
def West (w : Wheel) (o : Int) (y : Int → Bool) (s : Nat) (e : Int) : Prop :=
  ∀ n : Nat, ∃ d, First (evol y) (w.cell o) (s+n) d ∧ w.unit*d+n ≤ w.unit*e+w.slack true

/-- **The first disagreement moves east or west.** Up to any tick `t` it has kept up with `lead` parts of a cell a
tick, or it has begun to move west for good. -/
theorem east_or_west (h : w.sound = true) {d : Int} (f : First (evol y) (w.cell o) 0 d) (t : Nat) :
    (∃ s e, s ≤ t ∧ First (evol y) (w.cell o) s e ∧ West w o y s e) ∨
      ∃ e, First (evol y) (w.cell o) t e ∧ w.unit*d+w.lead*t ≤ w.unit*e+w.slack false := by
  have pack {s : Nat} {e : Int} (g : First (evol y) (w.cell o) s e) (c : (state w o y s e).1 = true) :
      West w o y s e := by
    intro n
    obtain ⟨e',g',_,le⟩ := go_west h g c n
    have := slack_ok (w := w) (o := o) (y := y) s e
    rw [c] at this
    exact ⟨e',g',by omega⟩
  rcases go_east h f t with ⟨s,e,_,hs,g,c⟩|⟨e,g,le⟩
  · exact Or.inl ⟨s,e,by omega,g,pack g c⟩
  · rw [Nat.zero_add] at g le
    cases c : (state w o y 0 d).1 with
    | true => exact Or.inl ⟨0,d,by omega,f,pack f c⟩
    | false =>
      have := slack_ok (w := w) (o := o) (y := y) 0 d
      rw [c] at this
      exact Or.inr ⟨e,g,by omega⟩

/-- Every leaf of the table is a westward one. -/
def Wheel.westward (w : Wheel) : Bool := w.table.all Tree.westward

/-- Without eastward leaves every first disagreement moves west at once. -/
theorem only_west (h : w.sound = true) (a : w.westward = true) {t : Nat} {d : Int}
    (f : First (evol y) (w.cell o) t d) : West w o y t d := by
  have c : (state w o y t d).1 = true := by
    refine westward_ok _ _ ?_
    unfold Wheel.westward at a
    rw [List.all_eq_true] at a
    unfold Wheel.tree
    by_cases lt : w.place o t d < w.table.length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
      exact a _ (List.getElem_mem lt)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
  intro n
  obtain ⟨e,g,_,le⟩ := go_west h f c n
  have := slack_ok (w := w) (o := o) (y := y) t d
  rw [c] at this
  exact ⟨e,g,by omega⟩

/-- No leaf of the table is a westward one. -/
def Wheel.onward (w : Wheel) : Bool := decide (w.table.length = w.size) && w.table.all Tree.onward

/-- Without westward leaves the first disagreement always keeps up. -/
theorem only_east (h : w.sound = true) (a : w.onward = true) {d : Int} (f : First (evol y) (w.cell o) 0 d) (t : Nat) :
    ∃ e, First (evol y) (w.cell o) t e ∧ w.unit*d+w.lead*t ≤ w.unit*e+w.slack false := by
  have no (s : Nat) (e : Int) : (state w o y s e).1 = false := by
    unfold Wheel.onward at a
    rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    refine onward_ok _ _ (a.2 _ ?_)
    have lt : w.place o s e < w.table.length := by rw [a.1]; exact w.place_lt h s e
    unfold Wheel.tree
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  rcases go_east h f t with ⟨s,e,_,_,_,c⟩|⟨e,g,le⟩
  · rw [no] at c; exact Bool.noConfusion c
  · rw [Nat.zero_add] at g le
    have := slack_ok (w := w) (o := o) (y := y) 0 d
    rw [no] at this
    exact ⟨e,g,by omega⟩

end

/-! ### Two columns -/

section
variable {w : Wheel} {o : Int} {y : Int → Bool}

theorem exists_first {e : Int → Bool} {b : Int} (west : ∀ i, i < b → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ∃ d, (∀ i, i < d → y i = e i) ∧ y d ≠ e d := by
  obtain ⟨i,hi⟩ := ne
  have : ∀ n : Nat, (∃ d, (∀ i, i < d → y i = e i) ∧ y d ≠ e d) ∨ ∀ i, i < b+n → y i = e i := by
    intro n
    induction n with
    | zero => exact Or.inr (fun i h => west i (by omega))
    | succ n ih =>
      rcases ih with h|h
      · exact Or.inl h
      · by_cases c : y (b+n) = e (b+n)
        · refine Or.inr (fun i hi => ?_)
          by_cases s : i = b+n
          · rw [s,c]
          · exact h i (by omega)
        · exact Or.inl ⟨b+n,h,c⟩
  rcases this (i-b+1).toNat with h|h
  · exact h
  · exact False.elim (hi (h i (by omega)))

/-- Every half-line of the history is the background's from some tick on. -/
def Restored (w : Wheel) (o : Int) (y : Int → Bool) : Prop :=
  ∀ c : Int, ∃ S : Nat, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = w.cell o t i

private theorem beyond_all (unit : 0 < w.unit) (lead : 0 < w.lead) {d : Int}
    (keep : ∀ t : Nat, ∃ e, First (evol y) (w.cell o) t e ∧ w.unit*d+w.lead*t ≤ w.unit*e+w.slack false) :
    Restored w o y := by
  intro c
  refine ⟨w.unit*(c-d+1).toNat+w.slack false,fun t ht i hi => ?_⟩
  obtain ⟨e,g,le⟩ := keep t
  refine g.1 i (Int.lt_of_le_of_lt hi ?_)
  apply Classical.byContradiction
  intro ge
  have a : (w.unit:Int)*e ≤ w.unit*c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have b : (t:Int) ≤ w.lead*t := by exact_mod_cast Nat.le_mul_of_pos_left t lead
  have m : (w.unit:Int)*(c-d+1) ≤ w.unit*((c-d+1).toNat:Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q : ((w.unit*(c-d+1).toNat+w.slack false : Nat) : Int) ≤ t := by exact_mod_cast ht
  push_cast at q
  rw [Int.mul_add,Int.mul_sub,Int.mul_one] at m
  omega

/-- **Restored or driven west.** A row equals the background far to the west and differs from it somewhere. Then every
half-line of its history equals the background's from some tick on, or the first disagreement moves west for good. -/
theorem restored_or_west (h : w.sound = true) (lead : 0 < w.lead) {b : Int} (west : ∀ i, i < b → y i = w.cell o 0 i)
    (ne : ∃ i, y i ≠ w.cell o 0 i) : Restored w o y ∨ ∃ s e, West w o y s e := by
  obtain ⟨d,f⟩ := exists_first west ne
  by_cases c : ∃ s e, West w o y s e
  · exact Or.inr c
  · refine Or.inl (beyond_all (w.sound_size h).2.2 lead (d := d) fun t => ?_)
    rcases east_or_west h f t with ⟨s,e,_,_,r⟩|r
    · exact False.elim (c ⟨s,e,r⟩)
    · exact r

theorem West.not_two (h : w.sound = true) {b : Int} (west : ∀ i, i < b → y i = w.cell o 0 i) {s : Nat} {e : Int}
    (g : West w o y s e) : ¬ TwoRepeat y := by
  rw [background_iff (w.cell_periodic h) west]
  rintro ⟨c,T,u⟩
  obtain ⟨d,f,le⟩ := g (w.unit*(e-c).toNat+w.slack true+T)
  refine f.2 ?_
  have unit := (w.sound_size h).2.2
  have a : d ≤ c := by
    apply Classical.byContradiction
    intro gt
    have a : (w.unit:Int)*c+w.unit ≤ w.unit*d := by
      have := Int.mul_le_mul_of_nonneg_left (show c+1 ≤ d by omega) (show (0:Int) ≤ w.unit by omega)
      rwa [Int.mul_add,Int.mul_one] at this
    have m : (w.unit:Int)*(e-c) ≤ w.unit*((e-c).toNat:Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    push_cast at le
    rw [Int.mul_sub] at m
    omega
  rw [u _ (by omega) _ a,w.evol_cell h]

theorem Restored.all (h : w.sound = true) (r : Restored w o y) : ∀ i, Repeats y i := by
  obtain ⟨T,P,pos,per⟩ := periodic_in_time (w.cell_periodic (o := o) h)
  intro i
  obtain ⟨S,hS⟩ := r i
  refine ⟨S+T,P,pos,fun t ht => ?_⟩
  show evol y (t+P) i = evol y t i
  rw [hS _ (by omega) i (Int.le_refl _),hS _ (by omega) i (Int.le_refl _),← w.evol_cell h,← w.evol_cell h,
    per t (by omega)]

/-- **Two repeating columns force all of them.** If a row equals the background far to the west and two columns of
its history repeat, then every column repeats. -/
theorem two_force_all (h : w.sound = true) (lead : 0 < w.lead) {b : Int}
    (west : ∀ i, i < b → y i = w.cell o 0 i) (two : TwoRepeat y) : ∀ i, Repeats y i := by
  by_cases ne : ∃ i, y i ≠ w.cell o 0 i
  · rcases restored_or_west h lead west ne with r|⟨s,e,g⟩
    · exact r.all h
    · exact False.elim (g.not_two h west two)
  · have eq : y = w.cell o 0 := by
      funext i
      exact Classical.byContradiction fun c => ne ⟨i,c⟩
    refine Restored.all (w := w) (o := o) h fun c => ⟨0,fun t _ i _ => ?_⟩
    rw [eq,w.evol_cell h]

/-- Outside the light cone of a change nothing differs. -/
theorem east_cone {x e : Int → Bool} {r : Int} (east : ∀ i, r < i → x i = e i) (t : Nat) :
    ∀ i, r+t < i → evol x t i = evol e t i := by
  induction t with
  | zero => intro i hi; exact east i (by omega)
  | succ t ih =>
    intro i hi
    rw [next_cell,next_cell,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- **A finite change is driven west**, by a deadline in its width. -/
theorem finite_west (h : w.sound = true) (lead : w.unit < w.lead) {d r : Int}
    (west : ∀ i, i < d → y i = w.cell o 0 i) (here : y d ≠ w.cell o 0 d)
    (east : ∀ i, r < i → y i = w.cell o 0 i) :
    ∃ s e, s ≤ w.unit*(r-d).toNat+w.slack false+1 ∧ First (evol y) (w.cell o) s e ∧ West w o y s e := by
  have rd : d ≤ r := by
    apply Classical.byContradiction
    intro c
    exact here (east d (by omega))
  rcases east_or_west h ⟨west,here⟩ (w.unit*(r-d).toNat+w.slack false+1) with q|⟨e,g,le⟩
  · exact q
  · refine False.elim (g.2 ?_)
    rw [← w.evol_cell h]
    refine east_cone east _ _ ?_
    apply Classical.byContradiction
    intro ge
    generalize hm : w.unit*(r-d).toNat+w.slack false+1 = m at *
    have a : (w.unit:Int)*e ≤ w.unit*(r+m) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have b : ((w.unit+1:Nat):Int)*m ≤ w.lead*m := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have q : ((w.unit*(r-d).toNat+w.slack false+1 : Nat) : Int) = m := by exact_mod_cast hm
    push_cast at q b
    rw [show ((r-d).toNat:Int) = r-d by omega,Int.mul_sub] at q
    rw [Int.mul_add] at a
    rw [Int.add_mul,Int.one_mul] at b
    omega

/-- **Jen's theorem on the background.** After a finite change, not empty, at most one column repeats. -/
theorem finite_change (h : w.sound = true) (lead : w.unit < w.lead) {l r : Int}
    (west : ∀ i, i < l → y i = w.cell o 0 i) (east : ∀ i, r < i → y i = w.cell o 0 i)
    (ne : ∃ i, y i ≠ w.cell o 0 i) : ¬ TwoRepeat y := by
  obtain ⟨d,f⟩ := exists_first west ne
  obtain ⟨s,e,_,_,g⟩ := finite_west h lead f.1 f.2 east
  exact g.not_two h west

/-- Without eastward leaves at most one column repeats, whatever stands to the east, unless the row is the
background itself. -/
theorem at_most_one (h : w.sound = true) (a : w.westward = true) {b : Int} (west : ∀ i, i < b → y i = w.cell o 0 i)
    (ne : ∃ i, y i ≠ w.cell o 0 i) : ¬ TwoRepeat y := by
  obtain ⟨d,f⟩ := exists_first west ne
  exact (only_west h a (t := 0) f).not_two h west

/-- Without westward leaves every half-line becomes the background, whatever stands to the east. -/
theorem always_restored (h : w.sound = true) (lead : 0 < w.lead) (a : w.onward = true) {b : Int}
    (west : ∀ i, i < b → y i = w.cell o 0 i) : Restored w o y := by
  by_cases ne : ∃ i, y i ≠ w.cell o 0 i
  · obtain ⟨d,f⟩ := exists_first west ne
    exact beyond_all (w.sound_size h).2.2 lead (d := d) fun t => only_east h a f t
  · have eq : y = w.cell o 0 := by
      funext i
      exact Classical.byContradiction fun c => ne ⟨i,c⟩
    exact fun c => ⟨0,fun t _ i _ => by rw [eq,w.evol_cell h]⟩

end
end Ruliology.CellularAutomata.Rule30Fronts

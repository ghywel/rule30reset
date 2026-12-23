module
public import Std
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

/-! Rule 30, numbering from the western tip eastwards.
    Arbitrary one-step jumps and the inverse choices of an edge. -/
@[expose] public section
namespace Rule30.Paired.Jumps
set_option autoImplicit false

abbrev Row := Nat → Bool

def step (x : Row) : Row
  | 0 => x 0
  | 1 => x 0 || x 1
  | j+2 => xor (x j) (x (j+1) || x (j+2))

def Agree (x y : Row) (e : Nat) := ∀ i, i < e → x i = y i
def Edge (x y : Row) (e : Nat) := Agree x y e ∧ x e ≠ y e

inductive Q where
  | A | B | C
  deriving DecidableEq

open Q
def tag (a b : Bool) : Q := if a then C else if b then B else A
def back : Bool → Q → Q
  | false, A => A
  | false, _ => C
  | true, A => C
  | true, B => A
  | true, C => B

theorem local_back (a b c : Bool) :
    tag a b = back (xor a (b || c)) (tag b c) := by
  revert a b c; decide

def scan (x : Row) (j : Nat) : Nat → Q → Q
  | 0, q => q
  | n+1, q => back (step x (j+2)) (scan x (j+1) n q)

def State (y : Row) (j : Nat) := tag (y j) (y (j+1))
def Same (x y : Row) (j n : Nat) :=
  ∀ i, j ≤ i → i < j+n → step x (i+2) = step y (i+2)

theorem scan_read {x y : Row} (j n : Nat) (h : Same x y j n) :
    State y j = scan x j n (State y (j+n)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have a : Same x y (j+1) n := fun i hi hi' => h i (by omega) (by omega)
    rw [scan,show j+(n+1)=j+1+n by omega,← ih _ a, h j (by omega) (by omega)]
    exact local_back _ _ _

def blank (q : Q) : Row
  | 0 => decide (q = C)
  | _+1 => decide (q = B)

theorem scan_write (x : Row) (j n : Nat) (q : Q) :
    ∃ y : Row, Same x y j n ∧ State y j = scan x j n q := by
  induction n generalizing j with
  | zero =>
    refine ⟨fun i => blank q (i-j), fun i h h' => by omega, ?_⟩
    unfold State
    simp only [Nat.sub_self,show j+1-j=1 by omega]
    cases q <;> rfl
  | succ n ih =>
    obtain ⟨y,h,hq⟩ := ih (j+1)
    let b := y (j+1) || y (j+2)
    let z : Row := fun i => if i=j then xor (step x (j+2)) b else y i
    have eq : ∀ i, j < i → z i = y i := by
      intro i hi; simp [z,show i ≠ j by omega]
    have first : step x (j+2) = step z (j+2) := by
      rw [step.eq_3 z,eq (j+1) (by omega),eq (j+2) (by omega)]
      rw [show z j = xor (step x (j+2)) b by simp [z]]
      change _ = xor (xor (step x (j+2)) b) b
      cases b <;> simp
    refine ⟨z, ?_, ?_⟩
    · intro i hi hi'
      by_cases e : i=j
      · subst i; exact first
      · rw [h i (by omega) (by omega), step.eq_3 y, step.eq_3 z, eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    · rw [scan,first,← hq]
      have a : State y (j+1) = State z (j+1) := by
        unfold State; rw [eq (j+1) (by omega),eq (j+1+1) (by omega)]
      rw [a]
      exact local_back _ _ _

/-- A jump of at least n + 2, allowing complete agreement thereafter. -/
def CanJump (x : Row) (j n : Nat) :=
  ∃ y, Edge x y j ∧ Agree (step x) (step y) (j+2+n)

def Pass (x : Row) (j n : Nat) :=
  (∃ q, scan x j n q = B) ∧ (∃ q, scan x j n q = C)

theorem local_heal (a b c d e f : Bool) (hne : c ≠ e)
    (h : xor a (b || c) = xor a (b || e))
    (h' : xor b (c || d) = xor b (e || f)) :
    b = true ∧ xor b (c || d) = false ∧
    ((tag c d = B ∧ tag e f = C) ∨ (tag c d = C ∧ tag e f = B)) := by
  revert a b c d e f; decide

theorem necessary {x : Row} {j n : Nat} (hj : 2 ≤ j) (h : CanJump x j n) :
    x (j-1) = true ∧ step x (j+1) = false ∧ Pass x j n := by
  obtain ⟨y,he,ha⟩ := h
  have hx : Same x x j n := fun _ _ _ => rfl
  have hy : Same x y j n := fun i _ hi => ha (i+2) (by omega)
  have px := scan_read _ _ hx
  have py := scan_read _ _ hy
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  have a := ha (i+2) (by omega)
  have b := ha (i+2+1) (by omega)
  rw [step,step,←he.1 i (by omega),←he.1 (i+1) (by omega)] at a
  change step x (i+1+2) = step y (i+1+2) at b
  rw [step,step,←he.1 (i+1) (by omega)] at b
  obtain ⟨u,v,w⟩ := local_heal _ _ _ _ _ _ he.2 a b
  refine ⟨u,v,?_⟩
  rcases w with w|w
  · exact ⟨⟨_,px.symm.trans w.1⟩,⟨_,py.symm.trans w.2⟩⟩
  · exact ⟨⟨_,py.symm.trans w.2⟩,⟨_,px.symm.trans w.1⟩⟩

theorem agree_step {x y : Row} {j : Nat} (a : Agree x y j) : Agree (step x) (step y) j := by
  intro i hi
  match i with
  | 0 => exact a 0 hi
  | 1 => rw [step,step,a 0 (by omega),a 1 hi]
  | k+2 => rw [step,step,a k (by omega),a (k+1) (by omega),a (k+2) hi]

theorem sufficient {x : Row} {j n : Nat} (hj : 2 ≤ j)
    (hp : x (j-1) = true) (hz : step x (j+1) = false) (hs : Pass x j n) :
    CanJump x j n := by
  have pick : ∃ q, scan x j n q = (if x j then B else C) := by
    cases x j
    · exact hs.2
    · exact hs.1
  obtain ⟨q,hq⟩ := pick
  obtain ⟨y,hy,ht⟩ := scan_write x j n q
  rw [hq] at ht
  have pair : x j ≠ y j ∧ (y j || y (j+1)) = true := by
    have ok : ∀ a b c : Bool, tag b c = (if a then B else C) →
        a ≠ b ∧ (b || c) = true := by decide
    exact ok _ _ _ ht
  let z := fun i => if i < j then x i else y i
  have left : Agree x z j := by
    intro i hi; simp [z,hi]
  have right : ∀ i, j ≤ i → z i = y i := by
    intro i hi; simp [z,Nat.not_lt.mpr hi]
  refine ⟨z, ⟨left,by rw [right _ (by omega)]; exact pair.1⟩, ?_⟩
  intro k hk
  by_cases h : k < j
  · exact agree_step left k h
  by_cases h0 : k=j
  · subst k
    obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
    change x (i+1) = true at hp
    rw [step,step,←left (i+1) (by omega),←left i (by omega),hp]
    simp
  by_cases h1 : k=j+1
  · subst k
    rw [hz,show j+1=j-1+2 by omega, step, ←left (j-1) (by omega),hp,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,
      right _ (by omega),right _ (by omega),pair.2]
    rfl
  obtain ⟨i,rfl⟩ : ∃ i,k=i+2 := ⟨k-2,by omega⟩
  rw [hy i (by omega) (by omega),step,step,right i (by omega),
    right (i+1) (by omega), right (i+2) (by omega)]

theorem jump_iff (x : Row) (j n : Nat) (hj : 2 ≤ j) :
    CanJump x j n ↔ x (j-1) = true ∧ step x (j+1) = false ∧ Pass x j n :=
  ⟨necessary hj,fun h => sufficient hj h.1 h.2.1 h.2.2⟩

/-! The endpoint also bounds the inverse problem. When a jump ends at e+2
and the reference is fixed, the alternate output at e+2 is known. Of the
four possible pairs at e,e+1 in the alternate predecessor, at most three
are possible. Knowing the pair gives the whole prefix back. -/

def code (y : Row) (e : Nat) : Q := tag (y (e+1)) (y e)

theorem recover_pair (a b c d e f : Bool) (h : tag b a = tag e d)
    (g : xor a (b || c) = xor d (e || f)) : a = d ∧ b = e := by
  revert a b c d e f; decide

theorem recover_prefix {y z : Row} {e : Nat} (h : Agree (step y) (step z) (e+2))
    (u : y e = z e) (v : y (e+1) = z (e+1)) : Agree y z (e+2) := by
  induction e with
  | zero =>
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u
    · exact v
  | succ e ih =>
    have w : y e = z e := by
      have a := h (e+2) (by omega)
      rw [step,step,u,v] at a
      cases h' : (z (e+1) || z (e+2)) <;> simpa [h'] using a
    have a := ih (fun i hi => h i (by omega)) w u
    intro i hi
    by_cases k : i < e+2
    · exact a _ k
    rw [show i = e+2 by omega]; exact v

theorem code_unique {x y z : Row} {e : Nat}
    (u : Edge (step x) (step y) (e+2)) (v : Edge (step x) (step z) (e+2))
    (h : code y e = code z e) : Agree y z (e+2) := by
  have b : step y (e+2) = step z (e+2) := by
    have p : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
    exact p _ _ _ u.2 v.2
  have p := recover_pair _ _ _ _ _ _ h b
  exact recover_prefix (fun i hi => (u.1 i hi).symm.trans (v.1 i hi)) p.1 p.2

theorem no_retreat {x y : Row} {j e : Nat} (h : Edge x y j)
    (u : Edge (step x) (step y) e) : j ≤ e := by
  apply Nat.le_of_not_gt; intro he
  exact u.2 (agree_step h.1 e he)

theorem origin_unique {x y z : Row} {e j k : Nat}
    (a : Edge x y j) (b : Edge x z k)
    (u : Edge (step x) (step y) (e+2)) (v : Edge (step x) (step z) (e+2))
    (h : code y e = code z e) : j = k := by
  have p := code_unique u v h
  have jle := no_retreat a u
  have kle := no_retreat b v
  by_cases lt : j < k
  · exact False.elim (a.2 ((b.1 _ lt).trans (p j (by omega)).symm))
  by_cases gt : k < j
  · exact False.elim (b.2 ((a.1 _ gt).trans (p k (by omega))))
  omega

theorem three_origins (x : Row) (e : Nat) :
    ∃ f : Q → Nat, ∀ (y : Row) (j : Nat),
      Edge x y j → Edge (step x) (step y) (e+2) → j = f (code y e) := by
  classical
  let P : Q → Nat → Prop := fun q k =>
    ∃ z, Edge x z k ∧ Edge (step x) (step z) (e+2) ∧ code z e = q
  let f : Q → Nat := fun q => if h : ∃ k, P q k then Classical.choose h else 0
  refine ⟨f, ?_⟩
  intro y j a b
  have h : ∃ k, P (code y e) k := ⟨j,y,a,b,rfl⟩
  obtain ⟨z,u,v,w⟩ := Classical.choose_spec h
  dsimp [f]
  rw [dite_eq_left h]
  exact origin_unique a u b v w.symm

def low (x : Nat) : Row := x.testBit

theorem sharp :
    Edge (low 11) (low 7) 2 ∧ Edge (low 11) (low 27) 4 ∧ Edge (low 11) (low 43) 5 ∧
    Edge (step (low 11)) (step (low 7)) 5 ∧
    Edge (step (low 11)) (step (low 27)) 5 ∧
    Edge (step (low 11)) (step (low 43)) 5 := by
  unfold Edge Agree
  decide

/-! A forward parser. The first enclosed run of ones has length one
modulo three. Each later enclosed run has length zero or two modulo
three. An incomplete run at the end never causes rejection. -/

def runs (x : Row) (j n : Nat) (first : Bool) (m : Nat) : Prop :=
  match n with
  | 0 => True
  | n+1 =>
    if step x (j+2) then runs x (j+1) n first (m+1)
    else ((m%3=1 ↔ first=true) ∧ runs x (j+1) n false 0)

def Has (x : Row) (j n : Nat) (s : Q) := ∃ q, scan x j n q = s

def Needs (a b c : Prop) (m : Nat) : Prop :=
  if m%3=0 then b ∧ c else if m%3=1 then a ∧ c else a ∧ b

def Want (a b c : Prop) (first : Bool) (m : Nat) :=
  if first then Needs a b c m else Needs a b c (m+1) ∨ Needs a b c (m+2)

theorem rotate (a b c : Prop) (m : Nat) : Needs b c a m ↔ Needs a b c (m+1) := by
  have gap : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases gap with h|h|h
  · simp [Needs,h,show (m+1)%3=1 by omega,and_comm]
  · simp [Needs,h,show (m+1)%3=2 by omega,and_comm]
  · simp [Needs,h,show (m+1)%3=0 by omega]

theorem rotate_want (a b c : Prop) (first : Bool) (m : Nat) :
    Want b c a first m ↔ Want a b c first (m+1) := by
  cases first
  · exact or_congr (rotate a b c (m+1)) (rotate a b c (m+2))
  · exact rotate a b c m

theorem white (a b c : Prop) (first : Bool) (m : Nat) :
    Want a False (b ∨ c) first m ↔
      (m%3=1 ↔ first=true) ∧ Want a b c false 0 := by
  have gap : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases gap with h|h|h
  · have h1 : (m+1)%3=1 := by omega
    have h2 : (m+2)%3=2 := by omega
    cases first <;> simp [Want,Needs,h,h1,h2] <;> grind
  · have h1 : (m+1)%3=2 := by omega
    have h2 : (m+2)%3=0 := by omega
    cases first <;> simp [Want,Needs,h,h1,h2] <;> grind
  · have h1 : (m+1)%3=0 := by omega
    have h2 : (m+2)%3=1 := by omega
    cases first <;> simp [Want,Needs,h,h1,h2] <;> grind

theorem scan_ones (x : Row) (j n : Nat) (h : step x (j+2) = true) :
    Has x j (n+1) A = Has x (j+1) n B ∧
    Has x j (n+1) B = Has x (j+1) n C ∧
    Has x j (n+1) C = Has x (j+1) n A := by
  have a : ∀ r, back true r = A ↔ r = B := by intro r; cases r <;> decide
  have b : ∀ r, back true r = B ↔ r = C := by intro r; cases r <;> decide
  have c : ∀ r, back true r = C ↔ r = A := by intro r; cases r <;> decide
  simp [Has,scan,h,a,b,c]

theorem scan_zero (x : Row) (j n : Nat) (h : step x (j+2) = false) :
    Has x j (n+1) A = Has x (j+1) n A ∧
    Has x j (n+1) B = False ∧
    Has x j (n+1) C = (Has x (j+1) n B ∨ Has x (j+1) n C) := by
  have a : ∀ r, back false r = A ↔ r = A := by intro r; cases r <;> decide
  have b : ∀ r, back false r ≠ B := by intro r; cases r <;> decide
  have c : ∀ r, back false r = C ↔ r = B ∨ r = C := by intro r; cases r <;> decide
  simp [Has,scan,h,a,b,c,exists_or]

theorem parser (x : Row) (j n : Nat) (first : Bool) (m : Nat) :
    Want (Has x j n A) (Has x j n B) (Has x j n C) first m ↔ runs x j n first m := by
  induction n generalizing j first m with
  | zero => simp [Has,scan,runs,Want,Needs]
  | succ n ih =>
    cases h : step x (j+2) with
    | false =>
      obtain ⟨a,b,c⟩ := scan_zero x j n h
      rw [a,b,c,white,runs,h,ih]
      rfl
    | true =>
      obtain ⟨a,b,c⟩ := scan_ones x j n h
      rw [a,b,c,rotate_want,runs,h,ih]
      rfl

theorem jump_runs_iff (x : Row) (j n : Nat) (hj : 2 ≤ j) :
    CanJump x j n ↔ x (j-1) = true ∧ step x (j+1) = false ∧ runs x j n true 0 := by
  rw [jump_iff x j n hj,← parser]
  rfl


/-! The same bound can be applied recursively. An endpoint and a
length-T ternary word suffice to specify the entire T-step edge path
against the given reference. -/
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

abbrev Grid := Nat → Nat → Bool

def row (a : Grid) (t : Nat) : Row := fun i => a i t

theorem row_step {a : Grid} (ha : Recurrence a) (t : Nat) :
    row a (t+1) = step (row a t) := by
  funext i
  match i with
  | 0 => exact ha.1 _
  | 1 => exact ha.2.1 _
  | k+2 => exact ha.2.2 _ _

def label (y : Row) : Nat → Q
  | 0 => A
  | 1 => if y 0 then B else A
  | e + 2 => code y e

theorem rewind {x y z : Row} {e j k : Nat}
    (a : Edge x y j) (b : Edge x z k)
    (u : Edge (step x) (step y) e) (v : Edge (step x) (step z) e)
    (h : label y e = label z e) : j = k := by
  have jle := no_retreat a u
  have kle := no_retreat b v
  match e with
  | 0 => omega
  | 1 =>
    have eq : y 0 = z 0 := by
      unfold label at h
      cases p : y 0 <;> cases q : z 0 <;> simp_all
    by_cases h1 : j < k
    · rw [show j=0 by omega] at a
      exact False.elim (a.2 ((b.1 _ (by omega)).trans eq.symm))
    by_cases h2 : k < j
    · rw [show k=0 by omega] at b
      exact False.elim (b.2 ((a.1 _ (by omega)).trans eq))
    omega
  | e+2 => exact origin_unique a b u v h

def Path (a b : Grid) (p : Nat → Nat) (T : Nat) :=
  ∀ t, t ≤ T → Edge (row a t) (row b t) (p t)

def labels (b : Grid) (p : Nat → Nat) (T : Nat) : Fin T → Q :=
  fun t => label (row b t.val) (p (t.val+1))

theorem history_unique {a b c : Grid} {p q : Nat → Nat} {T : Nat}
    (ha : Recurrence a) (hb : Recurrence b) (hc : Recurrence c)
    (u : Path a b p T) (v : Path a c q T)
    (last : p T = q T) (h : labels b p T = labels c q T) :
    ∀ t, t ≤ T → p t = q t := by
  induction T with
  | zero =>
    intro t ht
    rw [show t=0 by omega,last]
  | succ T ih =>
    have prev : p T = q T := by
      have x := u (T+1) (by omega)
      have y := v (T+1) (by omega)
      have e := congrFun h ⟨T,by omega⟩
      change label (row b T) (p (T+1)) = label (row c T) (q (T+1)) at e
      rw [row_step ha, row_step hb, last] at x
      rw [row_step ha, row_step hc] at y
      rw [last] at e
      exact rewind (u T (by omega)) (v T (by omega)) x y e
    have hi : labels b p T = labels c q T := by
      funext t
      exact congrFun h ⟨t.val,by omega⟩
    intro t ht
    by_cases h1 : t=T+1
    · exact h1.symm ▸ last
    exact ih (fun i ii => u i (by omega)) (fun i ii => v i (by omega)) prev hi t (by omega)


/-- A six-cell reference word determines the preceding edge. -/
theorem force_local (a b c d e f g : Bool)
    (h1 : xor a (b || c) = false)
    (h2 : xor b (c || d) = true)
    (h3 : xor c (d || e) = false)
    (h4 : xor d (e || f) = true)
    (h5 : xor e (f || g) ≠ true) : a = true ∧ b = false := by
  revert a b c d e f g; decide

theorem forced_five {x y : Row} {i : Nat}
    (h : Edge (step x) (step y) (i+6))
    (p : x i = true) (q : x (i+1) = true) (r : x (i+2) = false)
    (s : x (i+3) = false) (v : x (i+4) = false) (w : x (i+5) = true) :
    Edge x y (i+1) := by
  have h1 := (h.1 (i+2) (by omega)).symm
  have h2 := (h.1 (i+3) (by omega)).symm
  have h3 := (h.1 (i+4) (by omega)).symm
  have h4 := (h.1 (i+5) (by omega)).symm
  have h5 := Ne.symm h.2
  rw [step,step,p,q,r] at h1
  rw [step,step,q,r,s] at h2
  rw [step,step,r,s,v] at h3
  rw [step,step,s,v,w] at h4
  rw [step,step,v,w,Bool.true_or] at h5
  obtain ⟨a,b⟩ := force_local _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  refine ⟨?_,by rw [q,b]; decide⟩
  have eq : x i = y i := p.trans a.symm
  cases i with
  | zero =>
    intro k hk
    rw [show k=0 by omega]; exact eq
  | succ i =>
    have c := h.1 (i+2) (by omega)
    rw [step,step,p,a,Bool.true_or,Bool.true_or] at c
    have d : x i = y i := by simpa using c
    exact recover_prefix (fun k hk => h.1 k (by omega)) d eq

end Rule30.Paired.Jumps

module
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Two one-bit readings that omit the centre

The two readings are computed before the next centres are known.
The second future centre selects one reading. It determines the past
centre from the first future centre. At a last error the selected
reading must never return on that phase.

The four-symbol alphabet of the paired readings is optimal even when
the encoder has the whole row outside site zero. This lower bound is
over unrestricted Rule 30 rows, not only the single seed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EntryStreams
open Rule30Jen Rule30Realization

abbrev Row := Int → Bool
abbrev Pair := Bool × Bool

def reading (b : Bool) (x : Row) : Bool :=
  if x 1 then x (-2) ^^ b else x (-1)

def channel (b : Bool) (s : Nat) : Bool := reading b (cell s)

/-- Both precomputed bits depend only on the three indicated exterior cells. -/
theorem exterior {x y : Row} (w : x (-1) = y (-1)) (d : x (-2) = y (-2))
    (e : x 1 = y 1) (b : Bool) : reading b x = reading b y := by
  simp [reading,w,d,e]

private def out2 (d w c e f : Bool) : Pair :=
  let u := rule w c e
  (u,rule (rule d w c) u (rule c e f))

private theorem table (d w c e f : Bool) :
    (if e then d ^^ (out2 d w c e f).2 else w) = (c ^^ (out2 d w c e f).1) := by
  cases d <;> cases w <;> cases c <;> cases e <;> cases f <;> rfl

/-- The selected bit is exactly the change of the centre. -/
theorem selected (x : Row) :
    reading (evol x 2 0) x = (x 0 ^^ evol x 1 0) :=
  table (x (-2)) (x (-1)) (x 0) (x 1) (x 2)

def encode (x : Row) : Pair := (reading false x,reading true x)

def decode (z future : Pair) : Bool :=
  (if future.2 then z.2 else z.1) ^^ future.1

theorem correct (x : Row) :
    decode (encode x) (evol x 1 0,evol x 2 0) = x 0 := by
  have eq : decode (encode x) (evol x 1 0,evol x 2 0) =
      (reading (evol x 2 0) x ^^ evol x 1 0) := by
    simp only [decode,encode]
    cases evol x 2 0 <;> rfl
  rw [eq,selected,xor_xor_cancel]

private theorem repeats {s p : Nat} (clock : ∀ t, s ≤ t → cell t 0 = cell (t+p) 0)
    (t : Nat) (ht : s ≤ t) (n : Nat) : cell t 0 = cell (t+p*n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (clock _ (by omega))

private theorem read (t : Nat) :
    channel (cell (t+2) 0) t = (cell t 0 ^^ cell (t+1) 0) := selected (cell t)

/-- The onset at s+1 forces one selected stream to lose the value
at s permanently on its p-phase. -/
theorem noReturn {s p : Nat} (last : cell s 0 ≠ cell (s+p) 0)
    (clock : ∀ t, s < t → cell t 0 = cell (t+p) 0) (m : Nat) :
    channel (cell (s+2) 0) s ≠ channel (cell (s+2) 0) (s+p*(m+1)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => last (by rw [h, Nat.add_zero])
  have h : ∀ t, s+1 ≤ t → cell t 0 = cell (t+p) 0 := clock
  have n : cell s 0 ≠ cell (s+p*(m+1)) 0 := by
    intro eq
    apply last
    rw [Nat.mul_succ,show s+(p*m+p) = s+p+p*m by omega] at eq
    exact eq.trans (repeats h _ (by omega) m).symm
  have r (j : Nat) (lo : 0 < j) : cell (s+j) 0 = cell (s+p*(m+1)+j) 0 := by
    rw [show s+p*(m+1)+j = s+j+p*(m+1) by omega]
    exact repeats h _ (by omega) _
  intro eq
  rw [read,r 2 (by decide),read,← r 1 (by decide)] at eq
  exact n (Bool.xor_left_inj.mp eq)

/-- At period from zero the marker one tick before each return also
has a single fixed value. No fictitious finite predecessor is assumed. -/
theorem fromZero {p : Nat} (hp : 0 < p) (clock : ∀ t, cell t 0 = cell (t+p) 0)
    (m : Nat) : channel (cell 1 0) (p*(m+1)-1) = (cell (p-1) 0 ^^ cell 0 0) := by
  have h : ∀ t, 0 ≤ t → cell t 0 = cell (t+p) 0 := fun t _ => clock t
  have r (t : Nat) : cell t 0 = cell (t+p*(m+1)) 0 := repeats h t (by omega) _
  have pos : 0 < p*(m+1) := Nat.mul_pos hp (Nat.succ_pos m)
  rw [r 1,show 1+p*(m+1)=p*(m+1)-1+2 by omega,read]
  rw [show p*(m+1)-1+1=0+p*(m+1) by omega,← r 0]
  rw [Nat.mul_succ,show p*m+p-1=p-1+p*m by omega,← repeats h (p-1) (by omega) m]

/-- A sufficient return condition. At positive dates one return of
the selected bit at some multiple suffices to extend a proposed clock
one tick earlier. At the origin one hit of the specified colour rules
out the resulting pure clock. Both hypotheses are open on the seed. -/
theorem criterion
    (back : ∀ s p, 0 < p → ∃ m : Nat,
      channel (cell (s+2) 0) s = channel (cell (s+2) 0) (s+p*(m+1)))
    (start : ∀ p, 0 < p → ∃ m : Nat, channel true (p*(m+1)-1) = cell (p-1) 0) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,p,hp,clock⟩
  have extend (u : Nat) (lag : ∀ t, u ≤ t → cell t 0 = cell (t+p) 0) :
      ∀ t, cell t 0 = cell (t+p) 0 := by
    induction u with
    | zero => exact fun t => lag t (by omega)
    | succ s ih =>
      apply ih
      intro t ht
      by_cases h : s = t
      · subst t
        obtain ⟨m,hm⟩ := back s p hp
        exact Classical.byContradiction fun last => noReturn last lag m hm
      exact lag t (by omega)
  have all := extend T (fun t a => (clock t a).symm)
  obtain ⟨m,hm⟩ := start p hp
  have conflict : cell (p-1) 0 = (cell (p-1) 0 ^^ true) :=
    hm.symm.trans (fromZero hp all m)
  cases eq : cell (p-1) 0 <;> simp [eq] at conflict

/-! ## Lower bound for arbitrary encoders -/

/-- Any two different two-bit futures are realized by a single central
edit. The remaining initial row can be chosen white beyond radius two. -/
theorem anyPair (a b : Pair) (ne : a ≠ b) :
    ∃ x y : Row, (∀ i, i ≠ 0 → x i = y i) ∧ x 0 = false ∧ y 0 = true ∧
      (evol x 1 0,evol x 2 0) = a ∧ (evol y 1 0,evol y 2 0) = b ∧
      (∀ i, i < -2 ∨ 2 < i → x i = false) := by
  obtain ⟨u,v⟩ := a
  obtain ⟨r,s⟩ := b
  let d := if u == r then v ^^ u else if u then v else s
  let w := !r
  let e := u == r
  let f := v ^^ s
  have eq : out2 d w false e f = (u,v) ∧ out2 d w true e f = (r,s) := by
    unfold d w e f
    cases u <;> cases v <;> cases r <;> cases s <;> first | exact ⟨rfl,rfl⟩ | exact (ne rfl).elim
  let row := fun (c : Bool) (i : Int) =>
    if i = 0 then c else if i = -2 then d else if i = -1 then w else
    if i = 1 then e else if i = 2 then f else false
  refine ⟨row false,row true,?_,rfl,rfl,eq.1,eq.2,?_⟩
  · intro i hi
    simp [row,hi]
  · intro i h
    simp [row,show i≠0 by omega,show i≠-2 by omega,show i≠-1 by omega,
      show i≠1 by omega,show i≠2 by omega]

private def pack (a b c : Bool) : Fin 8 :=
  ⟨4*a.toNat+2*b.toNat+c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩

private def apart (a b : Fin 8) : Bool :=
  ((a.val &&& b.val) != a.val) && ((a.val &&& b.val) != b.val)

private theorem incomparable (a b c d e f : Bool) :
    (∃ i : Fin 3, (if i = 0 then a else if i = 1 then b else c) = false ∧
      (if i = 0 then d else if i = 1 then e else f) = true) →
    (∃ i : Fin 3, (if i = 0 then d else if i = 1 then e else f) = false ∧
      (if i = 0 then a else if i = 1 then b else c) = true) →
    apart (pack a b c) (pack d e f) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

set_option maxRecDepth 5000 in
private theorem antichain : ∀ a b c d : Fin 8, (apart a b && apart a c && apart a d &&
    apart b c && apart b d && apart c d) = false := by
  decide +kernel

/-- No fixed encoder with three values suffices, even if it sees the
whole initial row except site zero. -/
theorem noThree (label : Row → Fin 3) (answer : Fin 3 → Pair → Bool)
    (skip : ∀ x y : Row, (∀ i, i ≠ 0 → x i = y i) → label x = label y)
    (ok : ∀ x, answer (label x) (evol x 1 0,evol x 2 0) = x 0) : False := by
  have split (a b : Pair) (ne : a ≠ b) : ∃ i, answer i a = false ∧ answer i b = true := by
    obtain ⟨x,y,h,x0,y0,xa,yb,_⟩ := anyPair a b ne
    exact ⟨label x,by rw [← xa,ok,x0],by rw [skip x y h,← yb,ok,y0]⟩
  let code := fun a => pack (answer 0 a) (answer 1 a) (answer 2 a)
  have dif (a b : Pair) (ne : a ≠ b) : apart (code a) (code b) = true := by
    have aux (r s : Pair) (n : r ≠ s) : ∃ i : Fin 3,
        (if i = 0 then answer 0 r else if i = 1 then answer 1 r else answer 2 r) = false ∧
        (if i = 0 then answer 0 s else if i = 1 then answer 1 s else answer 2 s) = true := by
      obtain ⟨i,lo,hi⟩ := split r s n
      refine ⟨i,?_⟩
      have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases3 with h|h|h <;> subst i <;> exact ⟨lo,hi⟩
    exact incomparable _ _ _ _ _ _ (aux a b ne) (aux b a ne.symm)
  let a : Pair := (false,false)
  let b : Pair := (false,true)
  let c : Pair := (true,false)
  let d : Pair := (true,true)
  have h := antichain (code a) (code b) (code c) (code d)
  rw [dif a b (by decide),dif a c (by decide),dif a d (by decide),dif b c (by decide),
    dif b d (by decide),dif c d (by decide)] at h
  contradiction

end Ruliology.CellularAutomata.Rule30EntryStreams

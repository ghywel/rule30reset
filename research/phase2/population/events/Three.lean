module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Three columns without an empty transition

Index an event by the tick it leaves. The triple consists of sites j, j+1,
j+2 in that order. Phase p reads the repeating spatial word 11100 starting
at offset p. Time advances the phase by two, space by one.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

abbrev History := Nat → Int → Bool
abbrev Triple := Bool × Bool × Bool

def Law (x : History) : Prop :=
  ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))

theorem law_evol (r : Int → Bool) : Law (evol r) := fun _ _ => rfl
theorem law_seed : Law cell := fun _ _ => rfl

def triple (x : History) (t : Nat) (j : Int) : Triple :=
  (x t j, x t (j+1), x t (j+2))

def active (a b : Triple) : Bool :=
  (a.1 || b.1) && (a.2.1 || b.2.1) && (a.2.2 || b.2.2)

/-- N outgoing transitions at each of three columns, all birth, survival or death. -/
def Band (x : History) (s : Nat) (j : Int) (N : Nat) : Prop :=
  ∀ k, k < N → active (triple x (s+k) j) (triple x (s+k+1) j) = true

def bit (p : Nat) := decide (p % 5 < 3)
def motif (p : Nat) : Triple := (bit p, bit (p+1), bit (p+2))

/-- The two possible predecessors 001 and 010 of 111 have the same code. -/
def phase : Triple → Nat
  | (true,true,true) => 0
  | (true,true,false) => 1
  | (true,false,false) => 2
  | (false,true,true) => 4
  | _ => 3

private def test (a b c d e f g h i : Bool) : Bool :=
  let l := rule a b c
  let m := rule b c d
  let w := rule c d e
  let z := rule d e f
  let y := rule e f g
  let v := rule f g h
  let u := rule g h i
  let A := (d,e,f)
  let B := (w,z,y)
  let C := (rule m w z, rule w z y, rule z y v)
  let D := (rule (rule l m w) C.1 C.2.1, rule C.1 C.2.1 C.2.2,
            rule C.2.1 C.2.2 (rule y v u))
  !(active A B && active B C && active C D) ||
    ((A == motif (phase A) || A == (false,true,false)) && B == motif (phase A + 2))

set_option maxHeartbeats 1600000 in
private theorem table : ∀ a b c d e f g h i, test a b c d e f g h i = true := by
  decide +kernel

variable {x : History} {s N : Nat} {j : Int}

/-- Six possible first steps. The exceptional 010 can only occur at the start. -/
theorem first (law : Law x) (h : Band x s j 3) :
    let A := triple x s j
    (A = motif (phase A) ∨ A = (false,true,false)) ∧
      triple x (s+1) j = motif (phase A + 2) := by
  have v := table (x s (j-3)) (x s (j-2)) (x s (j-1)) (x s j) (x s (j+1))
    (x s (j+2)) (x s (j+3)) (x s (j+4)) (x s (j+5))
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  dsimp only [triple, Nat.add_zero] at h₀ h₁ h₂ ⊢
  unfold Law at law
  simp only [law, show j-1-1=j-2 by omega,show j-2-1=j-3 by omega,
    show j-2+1=j-1 by omega, Int.sub_add_cancel, Int.add_sub_cancel,
    show j+2-1=j+1 by omega,show j+3-1=j+2 by omega,show j+4-1=j+3 by omega,
    show j+1+1=j+2 by omega,show j+2+1=j+3 by omega,show j+3+1=j+4 by omega,
    show j+4+1=j+5 by omega] at h₀ h₁ h₂ ⊢
  simp only [test,h₀,h₁,h₂,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  exact v

private theorem motif_eq {a b : Nat} (e : a % 5 = b % 5) :
    motif a = motif b := by
  simp only [motif,bit, Prod.mk.injEq, decide_eq_decide]
  omega

private theorem phase_motif (p : Nat) : phase (motif p) = p % 5 := by
  rw [motif_eq (a:=p) (b:=p%5) (by omega)]
  generalize e : p % 5 = n
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

/-- From row s+1 through row s+N−2 the three columns follow the cycle
111, 100, 011, 110, 001 up to rotation. -/
theorem cycle (law : Law x) (h : Band x s j N) (k : Nat) (lo : 1 ≤ k) (hi : k+2 ≤ N) :
    triple x (s+k) j = motif (phase (triple x s j) + 2*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have q : Band x (s+k) j 3 := by
      intro a ha
      rw [Nat.add_assoc]
      exact h (k+a) (by omega)
    rw [←Nat.add_assoc,(first law q).2]
    by_cases z : k = 0
    · subst k
      rfl
    rw [ih (by omega) (by omega),phase_motif]
    apply motif_eq
    omega

/-- Repeated triples five ticks apart in the interior of the band. -/
theorem repeat_five (law : Law x) (h : Band x s j N) (k : Nat) (lo : 1 ≤ k) (hi : k+7 ≤ N) :
    triple x (s+k+5) j = triple x (s+k) j := by
  rw [Nat.add_assoc, cycle law h _ (by omega) (by omega), cycle law h _ lo (by omega)]
  apply motif_eq
  omega

/-- Two consecutive columns trace the same travelling word. -/
def Pair (x : History) (s : Nat) (j : Int) (N p : Nat) : Prop :=
  ∀ k, k < N → x (s+k) j = bit (p+2*k) ∧ x (s+k) (j+1) = bit (p+2*k+1)

/-- The four free bits are the two cells east of the pair on the first
row, then the second and third cells east of the second column on row two. -/
private def testEast (p : Nat) (a b c d : Bool) : Bool :=
  let f := rule (bit (p+1)) a b
  let g := rule (bit (p+3)) f c
  let h := rule (bit (p+5)) g (rule f c d)
  !((rule (bit p) (bit (p+1)) a == bit (p+3)) &&
    (rule (bit (p+2)) (bit (p+3)) f == bit (p+5)) &&
    (rule (bit (p+4)) (bit (p+5)) g == bit (p+7)) &&
    (rule (bit (p+6)) (bit (p+7)) h == bit (p+9))) ||
      (f == bit (p+4))

private theorem test_east : ∀ (p : Fin 5) (a b c d : Bool), testEast p a b c d = true := by
  decide +kernel

private theorem test_east_all (p : Nat) (a b c d : Bool) : testEast p a b c d = true := by
  have h := test_east ⟨p%5, by omega⟩ a b c d
  have hb (k : Nat) : bit (p%5+k) = bit (p+k) := by
    unfold bit
    rw [show (p%5+k)%5 = (p+k)%5 by omega]
  simp only [testEast,hb,show bit (p%5) = bit p by simp [bit]] at h
  exact h

variable {p : Nat}

/-- Five dates on two columns sufficing to force the next eastern bit. -/
theorem east_bit (law : Law x) (h : Pair x s j 5 p) :
    x (s+1) (j+2) = bit (p+4) := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have e (t : Nat) : rule (x t j) (x t (j+1)) (x t (j+2)) = x (t+1) (j+1) := by
    rw [law t (j+1),Int.add_sub_cancel,show j+1+1=j+2 by omega]
  have e₀ := e s
  have e₁ := e (s+1)
  have e₂ := e (s+2)
  have e₃ := e (s+3)
  have f (t : Nat) : rule (x t (j+1)) (x t (j+2)) (x t (j+3)) = x (t+1) (j+2) := by
    rw [law t (j+2),show j+2-1=j+1 by omega,show j+2+1=j+3 by omega]
  have g : rule (x (s+1) (j+2)) (x (s+1) (j+3)) (x (s+1) (j+4)) = x (s+2) (j+3) := by
    rw [law (s+1) (j+3),show j+3-1=j+2 by omega,show j+3+1=j+4 by omega]
  have v := test_east_all p (x s (j+2)) (x s (j+3)) (x (s+1) (j+3)) (x (s+1) (j+4))
  change x s j = bit p ∧ x s (j+1) = bit (p+1) at h₀
  change x (s+1) j = bit (p+2) ∧ x (s+1) (j+1) = bit (p+3) at h₁
  change x (s+2) j = bit (p+4) ∧ x (s+2) (j+1) = bit (p+5) at h₂
  change x (s+3) j = bit (p+6) ∧ x (s+3) (j+1) = bit (p+7) at h₃
  change x (s+4) j = bit (p+8) ∧ x (s+4) (j+1) = bit (p+9) at h₄
  simp only [testEast,← h₀.1,← h₀.2,← h₁.1,← h₁.2,← h₂.2,← h₃.1,← h₃.2,
    ← h₄.2,f,g,e₀,e₁,e₃] at v
  rw [h₂.1] at e₂
  simp only [e₂,beq_self_eq_true,Bool.true_and,Bool.not_true,Bool.false_or,beq_iff_eq] at v
  exact v

private def nextPair (a : Triple) : Bool × Bool :=
  (rule a.1 a.2.1 a.2.2, if a.2.2 then !a.2.1 else true)

private theorem next_pair (law : Law x) {t : Nat}
    (h : active (triple x t j) (triple x (t+1) j) = true) :
    (x (t+1) (j+1), x (t+1) (j+2)) = nextPair (triple x t j) := by
  simp only [active,Bool.and_eq_true] at h
  have he := h.2
  simp only [nextPair,triple, law t (j+1), law t (j+2), Int.add_sub_cancel,
    show j+1+1=j+2 by omega,show j+2-1=j+1 by omega] at he ⊢
  have aux : ∀ u v w : Bool, (v || rule u v w) = true →
      rule u v w = (if v then !u else true) := by decide
  exact Prod.ext rfl (aux _ _ _ he)

private theorem next_motif (p : Nat) :
    nextPair (motif p) = (bit (p+3), bit (p+4)) := by
  have he := motif_eq (a:=p) (b:=p%5) (by omega)
  have hb (k : Nat) : bit (p+k) = bit (p%5+k) := by
    unfold bit
    rw [show (p%5+k)%5 = (p+k)%5 by omega]
  rw [he,hb 3,hb 4]
  generalize e : p % 5 = n
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

/-- The middle and right columns continue through the penultimate row.
The left one can depart from the cycle a tick sooner. -/
theorem band_pair (law : Law x) (h : Band x s j N) (len : 3 ≤ N) :
    Pair x (s+1) (j+1) (N-1) (phase (triple x s j)+3) := by
  intro k bound
  rw [show j+1+1=j+2 by omega, show s+1+k=s+k+1 by omega]
  by_cases z : k = 0
  · subst k
    have f := (first law (s:=s) (j:=j) (fun i a => h i (by omega))).2
    exact Prod.mk.inj (congrArg Prod.snd f)
  have v := next_pair law (h k (by omega))
  rw [cycle law h k (by omega) (by omega), next_motif] at v
  rw [show phase (triple x s j)+3+2*k=phase (triple x s j)+2*k+3 by omega]
  exact Prod.mk.inj v

/-- Advance a forced pair by one site. Lose one tick at the start and three at the end. -/
theorem east (law : Law x) (h : Pair x s j N p) : Pair x (s+1) (j+1) (N-4) (p+3) := by
  intro k bound
  rw [show s+1+k=s+k+1 by omega,show j+1+1=j+2 by omega]
  have f : Pair x (s+k) j 5 (p+2*k) := by
    intro a ha
    rw [Nat.add_assoc,show p+2*k+2*a=p+2*(k+a) by omega]
    exact h (k+a) (by omega)
  rw [show p+3+2*k=p+2*k+3 by omega]
  exact ⟨(f 1 (by decide)).2,east_bit law f⟩

/-- Every four additional dates buy another forced eastern column. -/
theorem east_many (law : Law x) (h : Pair x s j N p) (m : Nat) :
    Pair x (s+m) (j+m) (N-4*m) (p+3*m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have a := east law ih
    rw [show (s+m)+1=s+(m+1) by omega,show (j+m)+1=j+((m+1:Nat):Int) by omega,
      show N-4*m-4=N-4*(m+1) by omega,show p+3*m+3=p+3*(m+1) by omega] at a
    exact a

/-- No uniform extension of the cycle to the initial or penultimate row. -/
theorem endpoints :
    (Band cell 0 (-1) 3 ∧ triple cell 0 (-1) = (false,true,false)) ∧
    ∃ x, Law x ∧ Band x 0 0 3 ∧ triple x 1 0 = (true,false,false) ∧
      triple x 2 0 = (true,true,true) := by
  constructor
  · refine ⟨?_,by decide⟩
    intro k hk
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with e|e|e <;> subst k <;> decide
  · refine ⟨evol (fun j => decide (j=(-2) ∨ j=0 ∨ j=1 ∨ j=2)),law_evol _,?_,
      by decide, by decide⟩
    intro k hk
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with e|e|e <;> subst k <;> decide

/-- Keeping the first date or dropping the fifth date both fail in general. -/
theorem east_sharp :
    (∃ x, Law x ∧ Pair x 0 0 5 0 ∧ x 0 2 ≠ bit 2) ∧
    (∃ x, Law x ∧ Pair x 0 0 4 2 ∧ x 1 2 ≠ bit 6) := by
  constructor
  · refine ⟨evol (fun j => decide (j=(-4) ∨ j=(-3) ∨ j=0 ∨ j=1 ∨ j=3)),
      law_evol _,?_,by decide⟩
    intro k hk
    have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases this with e|e|e|e|e <;> subst k <;> decide
  · refine ⟨evol (fun j => decide (j=(-2) ∨ j=(-1) ∨ j=0)),law_evol _,?_,by decide⟩
    intro k hk
    have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases this with e|e|e|e <;> subst k <;> decide

private theorem backward_bit (q : Nat) :
    xor (bit (q+2)) (bit q || bit (q+1)) = bit (q+4) := by
  have hb (k : Nat) : bit (q+k) = bit (q%5+k) := by
    unfold bit
    rw [show (q%5+k)%5 = (q+k)%5 by omega]
  rw [hb 2,hb 1,hb 4,show bit q = bit (q%5) by simp [bit]]
  generalize e : q%5 = n
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

/-- The western predecessor costs only the last date. -/
theorem west (law : Law x) (h : Pair x s j N p) : Pair x s (j-1) (N-1) (p+4) := by
  intro k hk
  have a := h k (by omega)
  have b := (h (k+1) (by omega)).1
  have c := law (s+k) j
  rw [←Nat.add_assoc,show p+2*(k+1)=p+2*k+2 by omega] at b
  rw [a.1,a.2,b] at c
  constructor
  · rw [show p+4+2*k=p+2*k+4 by omega,←backward_bit,c]
    unfold rule
    exact (show ∀ x y : Bool, x = xor (xor x y) y by decide) _ _
  · rw [Int.sub_add_cancel,a.1]
    unfold bit
    rw [show (p+4+2*k+1)%5=(p+2*k)%5 by omega]

theorem west_many (law : Law x) (h : Pair x s j N p) (m : Nat) :
    Pair x s (j-m) (N-m) (p+4*m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have a := west law ih
    rw [show (j-m)-1=j-((m+1:Nat):Int) by omega,show N-m-1=N-(m+1) by omega,
      show p+4*m+4=p+4*(m+1) by omega] at a
    exact a

/-- Three active columns fix a pair m sites east and n sites west of
the rightmost pair. Each statement gives all the indicated dates. -/
theorem wedge (law : Law x) (h : Band x s j N) (len : 3 ≤ N) (m n : Nat) :
    let q := phase (triple x s j)+3
    Pair x (s+1+m) (j+1+m) (N-1-4*m) (q+3*m) ∧
    Pair x (s+1) (j+1-n) (N-1-n) (q+4*n) :=
  ⟨east_many law (band_pair law h len) m, west_many law (band_pair law h len) n⟩

/-- At the first date only, a sparse predecessor 00001 may replace 11100. -/
def initialBit (sparse : Bool) (p : Nat) :=
  if sparse then decide (p%5 = 4) else bit p

def initial (sparse : Bool) (p : Nat) : Triple :=
  (initialBit sparse p, initialBit sparse (p+1), initialBit sparse (p+2))

private theorem pull (b : Bool) (p : Nat) :
    xor (bit (p+2)) (initialBit b p || initialBit b (p+1)) = initialBit b (p+4) := by
  cases b
  · exact backward_bit p
  · have h : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    simp only [initialBit,bit, ↓reduceIte]
    rcases h with e|e|e|e|e <;>
      simp [show (p+2)%5 = (p%5+2)%5 by omega,
        show (p+1)%5 = (p%5+1)%5 by omega,show (p+4)%5 = (p%5+4)%5 by omega,e]

/-- Recover the first row westward, including the exceptional launch. -/
theorem start_row (law : Law x) (h : Band x s j N) (len : 3 ≤ N) (m : Nat) (hm : m+2 ≤ N) :
    let A := triple x s j
    triple x s (j-m) = initial (A == (false,true,false)) (phase A+4*m) := by
  induction m with
  | zero =>
    have aux : ∀ a b c : Bool, let z := (a,b,c)
      z = motif (phase z) ∨ z = (false,true,false) →
        z = initial (z == (false,true,false)) (phase z) := by decide
    rw [show j-((0:Nat):Int)=j by omega]
    exact aux _ _ _ (first law (s:=s) (j:=j) (fun i u => h i (by omega))).1
  | succ m ih =>
    have u := ih (by omega)
    have w := ((wedge law h len 0 (m+1)).2 0 (by omega)).1
    let p := phase (triple x s j) + 4*m
    let b := triple x s j == (false,true,false)
    have wp : x (s+1) (j-m) = bit (p+2) := by
      rw [show j+1-((m+1:Nat):Int)=j-m by omega] at w
      rw [w]
      unfold bit p
      rw [show (phase (triple x s j)+3+4*(m+1)+2*0)%5 =
        (phase (triple x s j)+4*m+2)%5 by omega]
    have f := law s (j-m)
    change triple x s (j-m) = initial b p at u
    have u₀ : x s (j-m) = initialBit b p := congrArg Prod.fst u
    have u₁ : x s (j-m+1) = initialBit b (p+1) := congrArg (fun z => z.2.1) u
    rw [wp,u₀,u₁] at f
    change triple x s _ = initial b (phase (triple x s j) + 4*(m+1))
    rw [show phase (triple x s j) + 4*(m+1) = p+4 by unfold p; omega]
    have eq (q : Nat) : initialBit b (q+5) = initialBit b q := by simp [initialBit,bit]
    simp only [triple, initial, show j-((m+1:Nat):Int)=j-m-1 by omega,
      Int.sub_add_cancel,show j-m-1+2=j-m+1 by omega,
      show p+4+1=p+5 by omega,show p+4+2=(p+1)+5 by omega,eq,u₀,u₁,Prod.mk.injEq,
      and_true]
    rw [←pull,f]
    unfold rule
    exact (show ∀ x y : Bool, x = xor (xor x y) y by decide) _ _

private theorem edge_second (s : Nat) (hs : 1 ≤ s) :
    cell s (-(s:Int)+1) = true := by
  cases s with
  | zero => omega
  | succ t =>
    rw [show -((t+1:Nat):Int)+1=-(t:Int) by omega, cell,
      cell_eq_false_of_lt t _ (by omega), cell_left_edge]
    rfl

private theorem edge_four (s : Nat) (hs : 2 ≤ s) :
    triple cell s (-(s:Int)-1) = (false,true,true) ∧
    triple cell s (-(s:Int)) = (true,true,false) := by
  have q : cell s (-(s:Int)+2) = false := by
    cases s with
    | zero => omega
    | succ t =>
      rw [show -((t+1:Nat):Int)+2=-(t:Int)+1 by omega,cell, Int.add_sub_cancel,
        cell_left_edge, edge_second t (by omega)]
      rfl
  rw [triple,triple,Int.sub_add_cancel,show -(s:Int)-1+2=-(s:Int)+1 by omega,
    cell_eq_false_of_lt s _ (by omega),cell_left_edge,edge_second s (by omega),q]
  exact ⟨rfl,rfl⟩

private theorem no_gate (b : Bool) (q : Nat) :
    ¬ (initial b (q+4) = (false,true,true) ∧ initial b q = (true,true,false)) := by
  have eq (a : Nat) : initial b (q+a) = initial b (q%5+a) := by
    have aux (k : Nat) : initialBit b (q+k) = initialBit b (q%5+k) := by
      unfold initialBit bit
      rw [show (q%5+k)%5=(q+k)%5 by omega]
    rw [initial, initial, Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    rw [aux a,aux (a+1),aux (a+2)]
  rw [eq 4,show initial b q=initial b (q%5) from eq 0]
  exact (show ∀ (b : Bool) (k : Fin 5),
    ¬ (initial b (k.val+4) = (false,true,true) ∧ initial b k.val = (true,true,false))
    by decide) b ⟨q%5,by omega⟩

/-- The seed's left edge limits a three-column stretch of events. -/
theorem seed_bound (h : Band cell s j N) (age : 2 ≤ s) (inside : -(s:Int) ≤ j) :
    (N:Int) ≤ s+j+2 := by
  apply Classical.byContradiction
  intro longer
  let m := ((s:Int)+j).toNat
  have a := start_row law_seed h (by omega) (m+1) (by unfold m; omega)
  have b := start_row law_seed h (by omega) m (by unfold m; omega)
  dsimp only at a b
  rw [show j-((m+1:Nat):Int)=-(s:Int)-1 by unfold m; omega,(edge_four s age).1,
    show phase (triple cell s j)+4*(m+1)=phase (triple cell s j)+4*m+4 by omega] at a
  rw [show j-(m:Int)=-(s:Int) by unfold m; omega,(edge_four s age).2] at b
  exact no_gate _ _ ⟨a.symm,b.symm⟩

/-- For every a ≥ 3, some event into a tick between a and 2a inclusive
is empty on at least one of sites −1, 0 and +1. -/
theorem seed_empty (a : Nat) (ha : 3 ≤ a) :
    ∃ t, a ≤ t ∧ t ≤ 2*a ∧
      active (triple cell (t-1) (-1)) (triple cell t (-1)) = false := by
  apply Classical.byContradiction
  intro bad
  have h : Band cell (a-1) (-1) (a+1) := by
    intro k hk
    cases e : active (triple cell (a-1+k) (-1)) (triple cell (a-1+k+1) (-1)) with
    | true => rfl
    | false => exact False.elim (bad ⟨a-1+k+1,by omega,by omega,e⟩)
  have := seed_bound h (by omega) (by omega)
  omega

end Ruliology.CellularAutomata.Rule30EventWords

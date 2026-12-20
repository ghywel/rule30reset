module
public import EntryResidual

/-!
# A wrong exterior prediction needs three consecutive black ticks

There is no clock assumption on the candidate. Without 111 the only
remaining shape after an eastern fall would be two adjacent periodic
columns, excluded for the singleton by Jen.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EntryResidual
open Rule30Jen

private abbrev e (t : Nat) := cell t 1
private abbrev c (t : Nat) := cell t 0

private structure Bad (a : Nat → Bool) (s : Nat) : Prop where
  tests : ∀ t, s ≤ t → Pass a t
  wrong : c s ≠ a s
  short : ∀ t, s ≤ t → a t = true → a (t+1) = true → a (t+2) = false

variable {a : Nat → Bool} {s : Nat}

private theorem Bad.white (b : Bad a s) {t : Nat} (l : s ≤ t) (w : e t = false) :
    c t = (!a t) := by
  have step := (pass_iff a t).mp (b.tests _ l)
  change cell t 1 = false at w
  rw [w] at step
  simp at step
  have bad : cell t 0 ≠ a t := by
    intro eq
    have next := step.symm
    unfold miss at next
    rw [eq] at next
    have other : cell (t+1) 0 = a (t+1) := by
      cases x : cell (t+1) 0 <;> cases y : a (t+1) <;> simp_all
    exact b.wrong (close l (fun i h _ => b.tests i h) eq other)
  unfold c
  cases z : cell t 0 <;> cases q : a t <;> simp_all

private theorem Bad.fall (b : Bad a s) {t : Nat} (l : s ≤ t) (u : e (t+1) = true)
    (v : e (t+2) = false) :
    a t = true ∧ a (t+1) = true ∧ e t = true ∧ c t = false ∧
    c (t+1) = true ∧ c (t+2) = true := by
  obtain ⟨p,q,r,x,y⟩ := obstruction l (fun i h _ => b.tests i h) b.wrong u v
  refine ⟨p,q,r,x,y,?_⟩
  rw [b.white (by omega) v,b.short t l p q]; rfl

private theorem Bad.noThree (b : Bad a s) {t : Nat} (l : s ≤ t) (v : e t = true)
    (w : e (t+1) = true) : e (t+2) = false := by
  cases z : e (t+2) with
  | false => rfl
  | true =>
    exfalso
    have all (n : Nat) : e (t+n) = true ∧ e (t+n+1) = true ∧ e (t+n+2) = true := by
      induction n with
      | zero => exact ⟨v,w,z⟩
      | succ n ih =>
        obtain ⟨d,f,g⟩ := ih
        refine ⟨f,g,?_⟩
        cases last : e (t+n.succ+2) with
        | true => rfl
        | false =>
          obtain ⟨p,q,_,x,y,_⟩ := b.fall (t:=t+n+1) (by omega) g last
          have first : c (t+n) = false := by
            change rule (c (t+n)) (e (t+n)) (cell (t+n) 2) = true at f
            rw [d] at f
            cases h : c (t+n) <;> simp_all [rule]
          have r := (pass_iff a (t+n)).mp (b.tests _ (by omega))
          change (c (t+n) ^^ a (t+n)) = _ at r
          change a (t+n+2) = true at q
          change c (t+n+2) = true at y
          change cell (t+n) 1 = true at d
          change cell (t+n+1) 0 = false at x
          change cell (t+n+2) 0 = true at y
          unfold miss at r
          rw [first,d,x,y,p,q] at r
          have aa : a (t+n) = true := by simpa using r
          exact Bool.noConfusion (q.symm.trans (b.short _ (by omega) aa p))
    apply Rule30Prize.no_column_eventually_constant 1
    refine ⟨t,true,?_⟩
    intro j h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (all n).1

private theorem Bad.rise (b : Bad a s) {t : Nat} (l : s ≤ t) (v : e t = false)
    (w : e (t+1) = true) : c t = true ∧ e (t+2) = true ∧ e (t+3) = false := by
  have d : e (t+2) = true := by
    cases z : e (t+2) with
    | true => rfl
    | false => exact Bool.noConfusion (v.symm.trans (b.fall l w z).2.2.1)
  have g := b.noThree (by omega) w d
  obtain ⟨p,q,_⟩ := b.fall (t:=t+1) (by omega) d g
  refine ⟨?_,d,g⟩
  rw [b.white l v]
  cases f : a t with
  | false => rfl
  | true => exact Bool.noConfusion (q.symm.trans (b.short t l f p))

private theorem Bad.forward (b : Bad a s) {t : Nat} (l : s ≤ t) (v : e t = false)
    (x : c t = true) : e (t+1) = true := by
  cases w : e (t+1) with
  | true => rfl
  | false =>
    exfalso
    have all (n : Nat) : e (t+n) = false ∧ c (t+n) = true ∧ e (t+n+1) = false := by
      induction n with
      | zero => exact ⟨v,x,w⟩
      | succ n ih =>
        obtain ⟨d,f,g⟩ := ih
        have r : cell (t+n) 2 = true := by
          change rule (c (t+n)) (e (t+n)) (cell (t+n) 2) = false at g
          rw [d,f] at g
          cases k : cell (t+n) 2 <;> simp [k,rule] at g ⊢
        have r' : cell (t+n+1) 2 = true := by
          change rule (e (t+n)) (cell (t+n) 2) (cell (t+n) 3) = true
          rw [d,r]; rfl
        have rel : e (t+n+2) = (!c (t+n+1)) := by
          change rule (c (t+n+1)) (e (t+n+1)) (cell (t+n+1) 2) = _
          rw [g,r']; cases c (t+n+1) <;> rfl
        have next : c (t+n+1) = true := by
          cases k : c (t+n+1) with
          | true => rfl
          | false =>
            rw [k] at rel
            exact k.symm.trans (b.rise (by omega) g rel).1
        rw [next] at rel
        exact ⟨g,next,rel⟩
    apply Rule30Prize.no_column_eventually_constant 1
    refine ⟨t,false,?_⟩
    intro j h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (all n).1

private theorem Bad.impossible (b : Bad a s) : False := by
  obtain ⟨j,h,k,l⟩ := falls s
  have step (n : Nat) : e (j+3*n+1) = true ∧ e (j+3*n+2) = false := by
    induction n with
    | zero => exact ⟨k,l⟩
    | succ n ih =>
      have start := (b.fall (by omega) ih.1 ih.2).2.2.2.2.2
      have u := b.forward (by omega) ih.2 start
      obtain ⟨_,v,w⟩ := b.rise (by omega) ih.2 u
      rw [Nat.mul_succ,← Nat.add_assoc j]
      exact ⟨v,w⟩
  have data (n : Nat) :
      e (j+3*n) = true ∧ e (j+3*n+1) = true ∧ e (j+3*n+2) = false ∧
      c (j+3*n) = false ∧ c (j+3*n+1) = true ∧ c (j+3*n+2) = true := by
    obtain ⟨v,w⟩ := step n
    obtain ⟨_,_,x,y⟩ := b.fall (by omega) v w
    exact ⟨x,v,w,y⟩
  have same (t : Nat) (ht : j ≤ t) : c (t+3) = c t ∧ e (t+3) = e t := by
    let n := (t-j)/3
    obtain ⟨r,u,v,g,m,o⟩ := data n
    obtain ⟨r',u',v',g',m',o'⟩ := data (n+1)
    have tab : t = j+3*n ∨ t = j+3*n+1 ∨ t = j+3*n+2 := by unfold n; omega
    rcases tab with eq | eq | eq
    · rw [eq,show j+3*n+3=j+3*(n+1) by omega,g,g',r,r']; exact ⟨rfl,rfl⟩
    · rw [eq,show j+3*n+1+3=j+3*(n+1)+1 by omega,m,m',u,u']; exact ⟨rfl,rfl⟩
    · rw [eq,show j+3*n+2+3=j+3*(n+1)+2 by omega,o,o',v,v']; exact ⟨rfl,rfl⟩
  exact not_adjacent 0 ⟨j,3,by decide,fun t u => (same t u).1⟩
    ⟨j,3,by decide,fun t u => (same t u).2⟩

/-- A false positive forces a proposed black triple after each cutoff. -/
theorem triples {a : Nat → Bool} {s : Nat} (tests : ∀ t ≥ s, Pass a t)
    (wrong : cell s 0 ≠ a s) (N : Nat) :
    ∃ t ≥ N, a t = true ∧ a (t+1) = true ∧ a (t+2) = true := by
  apply Classical.byContradiction
  intro no
  have later : ∃ i ≥ s+N, cell i 0 ≠ a i := by
    apply Classical.byContradiction
    intro none
    have same (t : Nat) (h : s+N ≤ t) : cell t 0 = a t :=
      Classical.byContradiction fun ne => none ⟨t,h,ne⟩
    exact wrong (close (Nat.le_add_right s N) (fun i l _ => tests i l)
      (same _ (by omega)) (same _ (by omega)))
  obtain ⟨i,hi,ne⟩ := later
  apply Bad.impossible (a:=a) (s:=i)
  refine ⟨fun j h => tests _ (by omega),ne,?_⟩
  intro t h v w
  cases e : a (t+2) with
  | true => exact False.elim (no ⟨t,by omega,v,w,e⟩)
  | false => rfl

theorem noTriples {a : Nat → Bool} {T N : Nat}
    (short : ∀ i ≥ N, a i = true → a (i+1) = true → a (i+2) = false) :
    (∀ i ≥ T, Pass a i) ↔ (∀ i ≥ T, cell i 0 = a i) := by
  constructor
  · intro test s hs
    apply Classical.byContradiction
    intro wrong
    obtain ⟨j,le,g,k,f⟩ := triples (fun t h => test t (by omega)) wrong N
    exact Bool.noConfusion (f.symm.trans (short j le g k))
  · intro agree i hi
    rw [pass_iff]
    simp [miss,agree i hi,agree (i+1) (by omega),agree (i+2) (by omega)]

end Ruliology.CellularAutomata.Rule30EntryResidual

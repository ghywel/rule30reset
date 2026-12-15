import Ruliology.CellularAutomata.Rule30PeriodTwo

/-!
Two neighbouring columns determine eventual centre period two by a
base-four carry test. For pairs of successive ticks write R for the
right digit and Z for the digit of the complemented left column.
R has digit i+j. The signed digit j-i of Z is corrected by a borrow.
This file proves the discrete test, without real analysis or Schanuel.
-/
namespace PhaseTwo.TwoNeighbours
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30PeriodTwo

def digit (x y : Bool) := 2*x.toNat + y.toNat

def check (a a' r r' b b' i j : Bool) : Prop :=
  digit r r' = i.toNat + j.toNat ∧
  digit (!a) (!a') + i.toNat + b'.toNat = j.toNat + 4*b.toNat

instance (a a' r r' b b' i j : Bool) : Decidable (check a a' r r' b b' i j) := by
  unfold check
  infer_instance

def pair (t : Nat) (b b' i j : Bool) : Prop :=
  check (cell t (-1)) (cell (t+1) (-1)) (cell t 1) (cell (t+1) 1) b b' i j

def Test (T : Nat) :=
  ∃ b i j : Nat → Bool, ∀ n, pair (T+2*n) (b n) (b (n+1)) (i n) (j n)

private theorem equal_bits : ∀ a a' r r' b b' i : Bool,
    check a a' r r' b b' i i → b=b' ∧ a=(!b) ∧ a'=(!b) := by decide +kernel

private theorem force : ∀ a a' c r v b b' i j : Bool,
    check a a' r (rule c r v) b b' i j → r=true → c=true := by decide +kernel

-- The next right black implies a black centre at that next start
-- by the first digit of the next tested pair. This is all we need of it.
set_option synthInstance.maxSize 2048 in
private theorem local_step : ∀ a a' c r v b b' i j : Bool,
    let w := rule a c r
    let s := rule c r v
    let d := rule a' w s
    check a a' r s b b' i j →
    (s=true → w=false → d=true) →
    ((i ≠ j ∨ c=(!b)) → d=(!b')) ∧
    (c=(!b) → i ≠ j → b'=false ∧ d=true) ∧
    (b=false → c=true → w=false ∧ b'=false ∧ d=true) := by
  dsimp only
  decide +kernel

private theorem advance {t : Nat} {b b' i j e k l : Bool}
    (p : pair t b b' i j) (q : pair (t+2) b' e k l) :
    ((i ≠ j ∨ cell t 0=(!b)) → cell (t+2) 0=(!b')) ∧
    (cell t 0=(!b) → i ≠ j → b'=false ∧ cell (t+2) 0=true) ∧
    (b=false → cell t 0=true → cell (t+1) 0=false ∧ b'=false ∧ cell (t+2) 0=true) := by
  refine local_step (cell t (-1)) (cell (t+1) (-1)) (cell t 0)
    (cell t 1) (cell t 2) b b' i j p ?_
  intro s w
  have high : cell (t+2) 1 = true := by
    change rule (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2) = true
    change cell (t+1) 1 = true at s
    change cell (t+1) 0 = false at w
    rw [w,s]; rfl
  exact force _ _ (cell (t+2) 0) (cell (t+2) 1) (cell (t+2) 2) b' e k l q high

private theorem witness {T : Nat} {b i j : Nat → Bool}
    (h : ∀ n, pair (T+2*n) (b n) (b (n+1)) (i n) (j n)) (N : Nat) :
    ∃ n, N ≤ n ∧ i n ≠ j n := by
  apply Classical.byContradiction
  intro no
  have at_n (n : Nat) (lo : N ≤ n) : b n=b (n+1) ∧
      cell (T+2*n) (-1)=(!(b n)) ∧ cell (T+2*n+1) (-1)=(!(b n)) := by
    have eq := Classical.byContradiction (fun ne => no ⟨n,lo,ne⟩)
    have p := h n
    rw [show i n=j n from eq] at p
    exact equal_bits _ _ _ _ _ _ _ p
  have same (s : Nat) : b (N+s)=b N := by
    induction s with
    | zero => rfl
    | succ s ih => exact (at_n (N+s) (by omega)).1.symm.trans ih
  apply no_column_eventually_constant (-1)
  refine ⟨T+2*N, !(b N), fun t lo => ?_⟩
  let s := (t-(T+2*N))/2
  have a := (at_n (N+s) (by omega)).2
  rw [same] at a
  rcases show t=T+2*(N+s) ∨ t=T+2*(N+s)+1 by dsimp [s]; omega with e|e
  · exact e.symm ▸ a.1
  · exact e.symm ▸ a.2

theorem recover {T : Nat} (h : Test T) :
    ∃ A, ∀ n : Nat, cell (A+2*n) 0=true ∧ cell (A+2*n+1) 0=false := by
  obtain ⟨b,i,j,p⟩ := h
  have step (n : Nat) := advance (p n) (by
    have t := p (n+1)
    rw [show T+2*(n+1)=T+2*n+2 by omega] at t
    exact t : pair (T+2*n+2) (b (n+1)) (b (n+2)) (i (n+1)) (j (n+1)))
  obtain ⟨k,_,diff⟩ := witness p 0
  have follow (s : Nat) : cell (T+2*(k+1+s)) 0=(!(b (k+1+s))) := by
    induction s with
    | zero =>
      rw [Nat.add_zero,show T+2*(k+1)=T+2*k+2 by omega]
      exact (step k).1 (Or.inl diff)
    | succ s ih =>
      rw [show T+2*(k+1+(s+1))=T+2*(k+1+s)+2 by omega]
      exact (step (k+1+s)).1 (Or.inr ih)
  obtain ⟨m,lo,diff'⟩ := witness p (k+1)
  have a := follow (m-(k+1))
  rw [show k+1+(m-(k+1))=m by omega] at a
  have base := (step m).2.1 a diff'
  have clean (s : Nat) : b (m+1+s)=false ∧ cell (T+2*(m+1+s)) 0=true := by
    induction s with
    | zero =>
      rw [Nat.add_zero,show T+2*(m+1)=T+2*m+2 by omega]
      exact base
    | succ s ih =>
      rw [show T+2*(m+1+(s+1))=T+2*(m+1+s)+2 by omega]
      exact ((step (m+1+s)).2.2 ih.1 ih.2).2
  refine ⟨T+2*(m+1), fun s => ?_⟩
  rw [show T+2*(m+1)+2*s=T+2*(m+1+s) by omega]
  exact ⟨(clean s).2, ((step (m+1+s)).2.2 (clean s).1 (clean s).2).1⟩

theorem encode {T : Nat} (h : ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false) :
    Test T := by
  refine ⟨fun _ => false, fun k => cell (T+2*k) 1,
    fun k => cell (T+2*k) 1 || cell (T+2*k+1) 1, fun k => ?_⟩
  unfold pair
  dsimp only
  rw [m1_even h k,← show (!cell (T+2*k+1) 1) = cell (T+2*k+1) (-1) by
    rw [p1_odd h]; simp]
  have p : cell (T+2*k+1) 1 = rule true (cell (T+2*k) 1) (cell (T+2*k) 2) := by
    rw [← (h k).1]; rfl
  rw [p]
  cases cell (T+2*k) 1 <;> cases cell (T+2*k) 2 <;> decide

theorem iff_period_two :
    (∃ T, Test T) ↔ ∃ s, ∀ t, s ≤ t → center (t+2)=center t := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨A,alt⟩ := recover h
    refine ⟨A,fun t lo => ?_⟩
    let n := (t-A)/2
    unfold center
    rcases show t=A+2*n ∨ t=A+2*n+1 by dsimp [n]; omega with e|e
    · rw [show t+2=A+2*(n+1) by omega,e,(alt n).1,(alt (n+1)).1]
    · rw [show t+2=A+2*(n+1)+1 by omega,e,(alt n).2,(alt (n+1)).2]
  · rintro ⟨s,h⟩
    obtain ⟨T,alt⟩ := normalize h
    exact ⟨T,encode alt⟩

end PhaseTwo.TwoNeighbours

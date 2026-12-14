import Ruliology.CellularAutomata.Rule30PeriodTwo

/-!
Testing period two of the single seed from sites -2 and +2 alone.
None of the three intervening cells enters the test. Seven two-tick
steps of agreement suffice to eliminate any different interior.
-/
namespace PhaseTwo.Twin
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30PeriodTwo

def U (t : Nat) := cell t (-2)
def V (t : Nat) := cell t 2
def P (t : Nat) := U t || V (t+1)

/-- Read from a proposed black tick through three more ticks. -/
def Check (t : Nat) : Prop :=
  U t = U (t+1) ∧
  U (t+2) = !(P t || V (t+2)) ∧
  (V (t+1) = true → V (t+2) = !U t) ∧
  (V (t+2) = true → V (t+3) = !P t)

def Pass (T : Nat) : Prop := ∀ k, Check (T+2*k)
def Clock (T : Nat) : Prop :=
  ∀ k, cell (T+2*k) 0 = true ∧ cell (T+2*k+1) 0 = false

private theorem screen {t : Nat} (h : V t = true) :
    V (t+1) = !cell t 1 := by
  change rule (cell t 1) (V t) (cell t 3) = _
  rw [h]
  cases cell t 1 <;> rfl

theorem necessary {T : Nat} (h : Clock T) : Pass T := by
  intro k
  have e : U (T+2*k) = cell (T+2*k+1) 1 :=
    (m2_even h k).trans (p1_odd h k).symm
  have p : cell (T+2*k+2) 1 = P (T+2*k) := by
    change rule (cell (T+2*k+1) 0) (cell (T+2*k+1) 1) (V (T+2*k+1)) = _
    rw [(h k).2,← e]
    unfold P
    cases U (T+2*k) <;> cases V (T+2*k+1) <;> rfl
  have ne : U (T+2*k+2) = cell (T+2*k+3) 1 := by
    rw [show T+2*k+3=T+2*(k+1)+1 by omega, show T+2*k+2=T+2*(k+1) by omega]
    exact (m2_even h (k+1)).trans (p1_odd h (k+1)).symm
  refine ⟨(m2_even h k).trans (m2_odd h k).symm,?_,?_,?_⟩
  · rw [ne]
    change rule (cell (T+2*k+2) 0) (cell (T+2*k+2) 1) (V (T+2*k+2)) = _
    rw [p,show cell (T+2*k+2) 0=true by
      rw [show T+2*k+2=T+2*(k+1) by omega]; exact (h (k+1)).1]
    cases P (T+2*k) <;> cases V (T+2*k+2) <;> rfl
  · intro z; rw [e]; exact screen z
  · intro z; rw [← p]; exact screen z

/-- At black time, e is the expected +1, y the observed +2,
and a,b,c the actual interior. Ranks come from deleting dead ends
in the graph of 28 disagreements. -/
private def rank (e y a b c : Bool) : Nat :=
  if a && b && (c == e) then 0 else
  match e.toNat+2*y.toNat, a.toNat+2*b.toNat+4*c.toNat+8*y.toNat with
  | 0,4 => 7
  | 1,0 => 6
  | 0,0 | 0,2 => 5
  | 1,2 => 4
  | 0,1 | 0,6 | 0,7 => 3
  | 1,1 | 1,3 | 1,5 | 1,6 | 2,10 | 3,13 | 3,14 => 2
  | _,_ => 1

private theorem zero : ∀ e y a b c : Bool, rank e y a b c = 0 ↔
    a=true ∧ b=true ∧ c=e := by decide +kernel

private theorem bound : ∀ e y a b c : Bool, rank e y a b c ≤ 7 := by decide +kernel

private theorem descent : ∀ e y a b c j z : Bool,
    let g := !(e || y)
    let u := rule g a b
    let v := rule a b c
    let w := rule b c y
    (y=true → j=(!e) ∧ j=(!c)) →
    (j=true → z=(!g) ∧ z=(!w)) →
    rank (g || j) z (rule g u v) (rule u v w) (rule v w j) ≤
      rank e y a b c - 1 := by decide +kernel

private def value (t : Nat) :=
  rank (P t) (V (t+2)) (cell (t+2) (-1)) (cell (t+2) 0) (cell (t+2) 1)

private theorem move {t : Nat} (a : Check t) (b : Check (t+2)) :
    value (t+2) ≤ value t - 1 := by
  have guard1 : V (t+2) = true →
      V (t+3) = !P t ∧ V (t+3) = !cell (t+2) 1 :=
    fun h => ⟨a.2.2.2 h, screen h⟩
  have guard2 : V (t+3) = true →
      V (t+4) = !U (t+2) ∧ V (t+4) = !cell (t+3) 1 :=
    fun h => ⟨b.2.2.1 h, screen h⟩
  rw [a.2.1] at guard2
  change rank (U (t+2) || V (t+3)) (V (t+4))
    (rule (U (t+3)) (rule (U (t+2)) (cell (t+2) (-1)) (cell (t+2) 0)) (cell (t+3) 0))
    (rule (rule (U (t+2)) (cell (t+2) (-1)) (cell (t+2) 0)) (cell (t+3) 0) (cell (t+3) 1))
    (cell (t+4) 1) ≤ _
  have ub : U (t+3) = U (t+2) := b.1.symm
  rw [ub,a.2.1]
  exact descent (P t) (V (t+2)) (cell (t+2) (-1)) (cell (t+2) 0) (cell (t+2) 1)
    (V (t+3)) (V (t+4)) guard1 guard2

private theorem drop (T n : Nat) (h : ∀ k, k≤n → Check (T+2*k)) :
    value (T+2*n) ≤ 7-n := by
  induction n with
  | zero => exact bound _ _ _ _ _
  | succ n ih =>
    have lo := ih (fun k l => h k (by omega))
    have step := h (n+1) (by omega)
    rw [show T+2*(n+1)=T+2*n+2 by omega] at step ⊢
    have key := move (h n (by omega)) step
    omega

/-- Eight overlapping four-tick tests, ending at T+17, certify an
actual black-white pair at T+16,T+17 even with the interior hidden. -/
theorem acquire (T : Nat) (h : ∀ k, k≤7 → Check (T+2*k)) :
    cell (T+16) (-1)=true ∧ cell (T+16) 0=true ∧
    cell (T+16) 1=P (T+14) ∧ cell (T+17) 0=false := by
  have z : value (T+2*7) = 0 := Nat.eq_zero_of_le_zero (drop T 7 h)
  obtain ⟨w,c,e⟩ := (zero _ _ _ _ _).mp z
  refine ⟨w,c,e,?_⟩
  change rule (cell (T+16) (-1)) (cell (T+16) 0) (cell (T+16) 1) = false
  rw [w,c]
  rfl

theorem sufficient {T : Nat} (h : Pass T) : Clock (T+16) := by
  intro n
  have a := acquire (T+2*n) (fun k _ => by rw [Nat.add_assoc,← Nat.mul_add]; exact h _)
  rw [show T+16+2*n=T+2*n+16 by omega]
  exact ⟨a.2.1,a.2.2.2⟩

/-- The clock may have any onset or phase. The test mentions only
the two sites at distance two. -/
theorem two_sensors :
    (∃ t₀, ∀ t, t₀≤t → center (t+2) = center t) ↔ ∃ T, Pass T := by
  constructor
  · rintro ⟨t₀,h⟩
    obtain ⟨T,c⟩ := normalize h
    exact ⟨T,necessary c⟩
  · rintro ⟨T,h⟩
    have c := sufficient h
    refine ⟨T+16,fun t ht => ?_⟩
    let n := (t-(T+16))/2
    have cases : t=T+16+2*n ∨ t=T+16+2*n+1 := by dsimp [n]; omega
    unfold center
    rcases cases with e|e
    · rw [e,show T+16+2*n+2=T+16+2*(n+1) by omega,(c n).1,(c (n+1)).1]
    · rw [e,show T+16+2*n+1+2=T+16+2*(n+1)+1 by omega,(c n).2,(c (n+1)).2]

/-- Eight consecutive checks on one phase, reading offsets 0 through 17. -/
def Eight (t : Nat) := ∀ k : Nat, k≤7 → Check (t+2*k)

/-- A single test of a 19-tick window, with no phase supplied. -/
def Window (t : Nat) := Eight t ∨ Eight (t+1)

private theorem whiteLink {t : Nat} (a : cell t 0=true)
    (b : cell (t+1) 0=false) (c : cell (t+2) 0=true) :
    U t = cell (t+1) 1 := by
  change rule (rule (U t) (cell t (-1)) (cell t 0)) (cell (t+1) 0) (cell (t+1) 1) = true at c
  rw [a,b] at c
  revert c
  cases U t <;> cases cell t (-1) <;> cases cell (t+1) 1 <;> decide

/-- The five colours black, white, black, white, black force one check. -/
theorem local_check {t : Nat} (a : cell t 0=true)
    (b : cell (t+1) 0=false) (c : cell (t+2) 0=true)
    (d : cell (t+3) 0=false) (e : cell (t+4) 0=true) : Check t := by
  have w := whiteLink a b c
  have v := whiteLink (t:=t+2) c d e
  have p : cell (t+2) 1=P t := by
    change rule (cell (t+1) 0) (cell (t+1) 1) (V (t+1)) = _
    rw [b,← w]
    unfold P
    cases U t <;> cases V (t+1) <;> rfl
  refine ⟨?_,?_,fun h => by rw [w]; exact screen h,fun h => by rw [← p]; exact screen h⟩
  · have cc := c
    change rule (cell (t+1) (-1)) (cell (t+1) 0) (cell (t+1) 1)=true at c
    change rule (rule (U (t+1)) (cell (t+1) (-1)) (cell (t+1) 0))
      (cell (t+2) 0) (cell (t+2) 1) = false at d
    rw [b,cc] at d
    rw [b] at c
    rw [w]
    revert c d
    cases cell (t+1) (-1) <;> cases cell (t+1) 1 <;> cases U (t+1) <;>
      cases cell (t+2) 1 <;> decide
  · rw [v]
    change rule (cell (t+2) 0) (cell (t+2) 1) (V (t+2)) = _
    rw [c,p]
    cases P t <;> cases V (t+2) <;> rfl

private theorem from_black (t : Nat) (a : cell t 0=true)
    (h : ∀ j : Nat, j<18 → cell (t+j+1) 0 = !cell (t+j) 0) : Eight t := by
  have even (k : Nat) (l : k≤7) : cell (t+2*k) 0=true := by
    induction k with
    | zero => exact a
    | succ k ih =>
      rw [show t+2*(k+1)=t+(2*k+1)+1 by omega,h _ (by omega),← Nat.add_assoc,
        h _ (by omega),ih (by omega)]
      rfl
  intro k l
  have step (j : Nat) (u : j<4) :
      cell (t+2*k+(j+1)) 0 = !cell (t+2*k+j) 0 := by
    rw [← Nat.add_assoc,Nat.add_assoc t (2*k) j,h _ (by omega)]
  have b : cell (t+2*k+1) 0=false := by rw [step 0 (by decide),Nat.add_zero,even k l]; rfl
  have c : cell (t+2*k+2) 0=true := by rw [step 1 (by decide),b]; rfl
  have d : cell (t+2*k+3) 0=false := by rw [step 2 (by decide),c]; rfl
  exact local_check (even k l) b c d (by rw [step 3 (by decide),d]; rfl)

/-- A failed window forces two equal adjacent centres within ticks t..t+19. -/
theorem finite {t : Nat}
    (h : ∀ j : Nat, j<19 → cell (t+j+1) 0 = !cell (t+j) 0) : Window t := by
  cases a : cell t 0
  · right
    apply from_black (t+1) (by rw [h 0 (by decide),Nat.add_zero,a]; rfl)
    intro j l
    rw [show t+1+j=t+(j+1) by omega,h _ (by omega)]
  · exact Or.inl (from_black t a (fun j l => h _ (by omega)))

/-- Overlapping passing windows force a change at the hidden centre. -/
theorem overlap {t : Nat} (a : Window t) (b : Window (t+1)) :
    cell (t+18) 0 = !cell (t+17) 0 := by
  rcases a with x|x
  · have z := (acquire _ x).2.2.2
    rcases b with y|y
    · exact False.elim (Bool.false_ne_true (z.symm.trans (acquire _ y).2.1))
    · rw [z]
      exact (acquire _ y).2.1
  · rw [show cell (t+17) 0=true from (acquire _ x).2.1]
    exact (acquire _ x).2.2.2

/-- Period two reduces to testing every sufficiently late window of
two columns. There is no parity parameter or distinguished starting tick. -/
theorem phase_free :
    (∃ t₀, ∀ t, t₀≤t → center (t+2)=center t) ↔ ∃ S, ∀ t, S≤t → Window t := by
  constructor
  · intro h
    obtain ⟨T,p⟩ := two_sensors.mp h
    refine ⟨T,fun t l => ?_⟩
    have yes (j : Nat) : Eight (T+2*j) := by
      intro k _
      rw [Nat.add_assoc,← Nat.mul_add]
      exact p _
    let j := (t-T)/2
    by_cases e : t=T+2*j
    · exact Or.inl (e ▸ yes j : Eight t)
    · right
      rw [show t+1=T+2*(j+1) by dsimp [j]; omega]
      exact yes _
  · rintro ⟨S,h⟩
    have flip (t : Nat) (l : S+17≤t) : cell (t+1) 0 = !cell t 0 := by
      have z := overlap (h (t-17) (by omega)) (h _ (by omega))
      rwa [show t-17+18=t+1 by omega,show t-17+17=t by omega] at z
    refine ⟨S+17,fun t l => ?_⟩
    unfold center
    rw [show t+2=t+1+1 by omega,flip _ (by omega),flip t l,Bool.not_not]

end PhaseTwo.Twin

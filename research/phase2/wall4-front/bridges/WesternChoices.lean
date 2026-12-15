import Forks

/-!
The diagonal west measurements on black ticks and the consecutive
eastern measurements on white ticks preserve the first index of difference.
This identifies real branches of the two observed languages exactly.
-/

namespace PhaseTwo.WesternChoices
open Ruliology.CellularAutomata Rule30Jen Rule30PeriodTwo PhaseTwo.Forks

def west (T i k : Nat) := cell (T+2*i) (-((2*(k+1):Nat):Int))
def kick (T i : Nat) := cell (T+2*i+1) 1

def Agree (a b d : Nat) := ∀ k : Nat, k<d → cell a (-(k:Int)) = cell b (-(k:Int))

private theorem march {a b d : Nat} (h : Agree a b d)
    (same : ∀ j, cell (a+j) 0 = cell (b+j) 0) :
    ∀ p k : Nat, p+k<d → cell (a+p) (-(k:Int)) = cell (b+p) (-(k:Int)) := by
  intro p
  induction p with
  | zero => simpa [Agree] using h
  | succ p ih =>
    intro k lt
    cases k with
    | zero => exact same (p+1)
    | succ k =>
      rw [← Nat.add_assoc,← Nat.add_assoc b,cell,cell,
        show -((k+1:Nat):Int)-1 = -((k+2:Nat):Int) by omega,
        show -((k+1:Nat):Int)+1 = -(k:Int) by omega,
        ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

variable {T : Nat} (alt : Alternates T)

include alt

private theorem offset (i k : Nat) :
    cell (T+2*i+k) 0=decide (k%2=0) := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · rw [show T+2*i+k = T+2*(i+k/2) by omega,(alt _).1,decide_eq_true h]
  · rw [show T+2*i+k = T+2*(i+k/2)+1 by omega,(alt _).2,decide_eq_false (by omega)]

private theorem nearer (i j m : Nat) (h : ∀ k, k<m → west T i k=west T j k) :
    Agree (T+2*i) (T+2*j) (2*(m+1)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro lt
    rcases Nat.mod_two_eq_zero_or_one k with p|p
    · by_cases z : k=0
      · subst k; exact (alt i).1.trans (alt j).1.symm
      have e := h (k/2-1) (by omega)
      unfold west at e
      rwa [show 2*(k/2-1+1)=k by omega] at e
    · apply Classical.byContradiction
      intro ne
      have s : Split (T+2*i) (T+2*j) k :=
        ⟨fun u l => ih u l (by omega),ne⟩
      have w := (countdown s (fun u _ => (offset alt i u).trans (offset alt j u).symm)).2.1
      rw [offset alt,decide_eq_true (by omega)] at w
      contradiction

/-- With equal shorter prefixes, the two next bits differ on the west
exactly when the two next kicks differ. -/
theorem next_iff (i j m : Nat) (h : ∀ k, k<m → west T i k=west T j k) :
    west T i m=west T j m ↔ kick T (i+m)=kick T (j+m) := by
  have same (p : Nat) := (offset alt i p).trans (offset alt j p).symm
  constructor
  · intro eq
    have longer : ∀ k, k<m+1 → west T i k=west T j k := by
      intro k l
      by_cases q : k=m
      · rwa [q]
      exact h k (by omega)
    have left := march (nearer alt i j (m+1) longer) same (2*m+1) 1 (by omega)
    rw [show T+2*i+(2*m+1)=T+2*(i+m)+1 by omega,
        show T+2*j+(2*m+1)=T+2*(j+m)+1 by omega] at left
    unfold kick
    rw [p1_odd alt,p1_odd alt]
    exact congrArg Bool.not left
  · intro eq
    apply Classical.byContradiction
    intro ne
    have s : Split (T+2*i) (T+2*j) (2*(m+1)) := ⟨nearer alt i j m h,ne⟩
    have v := (countdown s (fun p _ => same p)).2.2
    rw [show T+2*i+(2*(m+1)-1)=T+2*(i+m)+1 by omega,
        show T+2*j+(2*(m+1)-1)=T+2*(j+m)+1 by omega] at v
    exact v eq

theorem blocks (i j m : Nat) :
    (∀ k, k<m → west T i k = west T j k) ↔
      ∀ k, k<m → kick T (i+k) = kick T (j+k) := by
  constructor
  · exact fun h k l => (next_iff alt i j k (fun r p => h r (by omega))).mp (h k l)
  · intro h k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro l
      exact (next_iff alt i j k (fun r p => ih r p (by omega))).mpr (h k l)

/-- Alternative readings on the same seed, compared only after the cutoff. -/
theorem choice (i m S : Nat) :
    (∃ j, S≤j ∧ (∀ k, k<m → west T i k=west T j k) ∧ west T i m≠west T j m) ↔
    (∃ j, S≤j ∧ (∀ k, k<m → kick T (i+k)=kick T (j+k)) ∧ kick T (i+m)≠kick T (j+m)) := by
  constructor
  · rintro ⟨j,s,h,e⟩
    exact ⟨j,s,(blocks alt i j m).mp h,fun a => e ((next_iff alt i j m h).mpr a)⟩
  · rintro ⟨j,s,h,e⟩
    have w := (blocks alt i j m).mpr h
    exact ⟨j,s,w,fun a => e ((next_iff alt i j m w).mp a)⟩

/-- Every length, after every cutoff, gives at least one actual branch. -/
theorem real (m S : Nat) :
    ∃ i j, S≤i ∧ i<j ∧ (∀ k, k<m → west T i k=west T j k) ∧ west T i m≠west T j m := by
  obtain ⟨a,b,lo,lt,⟨q,lag⟩,ph,same,diff,_⟩ :=
    branches alt (2*(m+1)) 1 S (by omega) (by decide)
  let i := (a-T)/2
  let j := (b-T)/2
  have x : T+2*i=a := by dsimp [i]; omega
  have y : T+2*j=b := by dsimp [j]; omega
  refine ⟨i,j,by omega,by omega,?_,?_⟩
  · intro k l
    have t := congrFun (congrFun same 0) (2*(k+1))
    unfold west
    rw [x,y]
    simpa [inside,show 2*(k+1)<2*(m+1) by omega] using t
  · unfold west
    rwa [x,y]

private theorem first_two (i : Nat) :
    west T i 0 = kick T i ∧ west T i 1 = kick T (i+1) := by
  change cell (T+2*i) (-2) = cell (T+2*i+1) 1 ∧
    cell (T+2*i) (-4) = cell (T+2*(i+1)+1) 1
  rw [m2_even alt,p1_odd alt,p1_odd alt,
    show T+2*(i+1)+1=T+2*i+3 by omega,← m3_odd alt i]
  change _ ∧ cell (T+2*i) (-4) =
    !rule (cell (T+2*i) (-4)) (cell (T+2*i) (-3)) (cell (T+2*i) (-2))
  rw [m3_even alt,m2_even alt]
  cases cell (T+2*i+1) (-1) <;> cases cell (T+2*i) (-4) <;> exact ⟨rfl,rfl⟩

/-- A black first site forces the second to be white. -/
theorem pin (i : Nat) (h : west T i 0 = true) : west T i 1 = false := by
  rw [(first_two alt i).1] at h
  rw [(first_two alt i).2]
  unfold kick at *
  rw [p1_odd alt] at h
  rw [p1_odd alt,show T+2*(i+1)+1=T+2*i+3 by omega,golden alt i (by simpa using h)]
  rfl

/-- All other two-site words actually recur in every suffix. -/
theorem pairs (S : Nat) (a b : Bool) :
    (∃ i, S≤i ∧ west T i 0=a ∧ west T i 1=b) ↔ (a && b)=false := by
  constructor
  · rintro ⟨i,_,rfl,rfl⟩
    cases h : west T i 0
    · rfl
    · rw [pin alt i h]; rfl
  · intro ok
    cases a
    · obtain ⟨i,j,lo,lt,same,ne⟩ := real alt 1 S
      have eq := same 0 (by decide)
      have w : west T i 0 = false := by
        cases h : west T i 0
        · rfl
        · exact False.elim (ne ((pin alt i h).trans (pin alt j (eq.symm.trans h)).symm))
      by_cases h : west T i 1 = b
      · exact ⟨i,lo,w,h⟩
      · exact ⟨j,by omega,eq.symm.trans w,by
          revert ne h; cases west T i 1 <;> cases west T j 1 <;> cases b <;> decide⟩
    · have z : b=false := by simpa using ok
      obtain ⟨i,j,lo,lt,_,ne⟩ := real alt 0 S
      by_cases h : west T i 0 = true
      · exact ⟨i,lo,h,(pin alt i h).trans z.symm⟩
      · have r : west T j 0 = true := by
          revert ne h; cases west T i 0 <;> cases west T j 0 <;> decide
        exact ⟨j,by omega,r,(pin alt j r).trans z.symm⟩

end PhaseTwo.WesternChoices

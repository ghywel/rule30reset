module
public import Wave

/-!
# Sharp eastern lookahead

Consider the eastern clock under the travelling drive. When B is a
candidate arrival at phase 1, how many initial bits strictly east of
the monitored site determine the clock through B? For B = 10, 13, 16, …,
a masked mismatch makes two more bits relevant than the farthest
possible first mismatch that can arrive by B.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.EastClock

def reach (B : Nat) : Nat :=
  B / 3 + if B % 3 = 1 then (if 10 ≤ B then 3 else 1) else 2

/-- The first mismatch is d places to the right, counting from site zero. -/
def AtDistance (r : Int → Bool) (p : Int) (d : Nat) : Prop :=
  0 < d ∧ (∀ i : Int, 0 ≤ i → i < d → r i = wave (p+i)) ∧ r d ≠ wave (p+d)

variable {r s : Int → Bool} {p : Int} {d e B : Nat}

private theorem long (far : reach B < d) : B < time r 0 p d := by
  unfold reach at far
  unfold time clock
  split at far <;> try split at far
  all_goals split <;> omega

private theorem need_one (ph : (p + 2*B)%5 = 1) (special : (p+d)%5 = 2)
    (lo : 3*d ≤ B+3) : d+1 ≤ reach B := by
  unfold reach
  (repeat' split) <;> omega

private theorem need_five (ph : (p + 2*B)%5 = 1) (special : (p+d)%5 = 2)
    (pos : 0 < d) (lo : 3*d+7 ≤ B) : d+5 ≤ reach B := by
  unfold reach
  (repeat' split) <;> omega

private theorem truncate (d B w : Nat)
    (h : B+4 < 3*d+w) : min (clock (3*d+w)) (B+1) = B+1 := by
  unfold clock
  split <;> omega

private theorem equal_distance (ph : (p + 2*B)%5 = 1) (pos : 0 < d)
    (agree : ∀ i : Int, 1 ≤ i → i ≤ reach B → r i = s i) :
    min (time r 0 p d) (B+1) = min (time s 0 p d) (B+1) := by
  by_cases special : (p+d)%5 = 2
  · have a := (show (p+d)%5 ≠ 0 by omega)
    have b := (show (p+d)%5 ≠ 1 by omega)
    have c := (show (p+d)%5 ≠ 3 by omega)
    have f := (show (p+d)%5 ≠ 4 by omega)
    simp only [time,weight,Int.zero_add,a,b,c,f,↓reduceIte]
    by_cases h : 3*d ≤ B+3
    · have m := need_one ph special h
      rw [agree (d+1) (by omega) (by omega)]
      by_cases h' : 3*d+7 ≤ B
      · have n := need_five ph special pos h'
        rw [agree (d+2) (by omega) (by omega), agree (d+3) (by omega) (by omega),
          agree (d+4) (by omega) (by omega), agree (d+5) (by omega) (by omega)]
      split
      · rfl
      · rw [truncate _ _ _ (by (repeat' split) <;> omega),
          truncate _ _ _ (by (repeat' split) <;> omega)]
    · rw [truncate _ _ _ (by (repeat' split) <;> omega),
        truncate _ _ _ (by (repeat' split) <;> omega)]
  · have h : (p+d)%5=0 ∨ (p+d)%5=1 ∨ (p+d)%5=3 ∨ (p+d)%5=4 := by omega
    rcases h with a|a|a|a <;> simp [time,weight,a]

private theorem far_of_lt (hr : AtDistance r p d) (hs : AtDistance s p e)
    (agree : ∀ i : Int, 1 ≤ i → i ≤ reach B → r i = s i) (lt : d < e) : reach B < d := by
  have := hr.1
  apply Classical.byContradiction
  intro contra
  apply hr.2.2
  rw [agree d (by omega) (by omega),hs.2.1 d (by omega) (by omega)]

/-- Agreement on the stated prefix determines arrival time through B,
including whether the arrival is later. -/
theorem reach_sufficient (ph : (p + 2*B)%5 = 1)
    (hr : AtDistance r p d) (hs : AtDistance s p e)
    (agree : ∀ i : Int, 1 ≤ i → i ≤ reach B → r i = s i) :
    min (time r 0 p d) (B+1) = min (time s 0 p e) (B+1) := by
  by_cases lt : d < e
  · have h := far_of_lt hr hs agree lt
    have a := long (r:=r) (p:=p) h
    have b := long (r:=s) (p:=p) (d:=e) (B:=B) (by omega)
    omega
  by_cases gt : e < d
  · have h := far_of_lt hs hr (B:=B) (fun i lo hi => (agree i lo hi).symm) gt
    have a := long (r:=s) (p:=p) h
    have b := long (r:=r) (p:=p) (d:=d) (B:=B) (by omega)
    omega
  have : d=e := by omega
  subst e
  exact equal_distance ph hr.1 agree

private def SharpAt (p : Int) (B : Nat) : Prop :=
  ∃ (r s : Int → Bool) (d e : Nat), AtDistance r p d ∧ AtDistance s p e ∧
    (∀ i : Int, i ≠ reach B → r i = s i) ∧
    r (reach B) ≠ s (reach B) ∧ time r 0 p d = B ∧ B < time s 0 p e

private def launch (p : Int) (d : Nat) (z : Int → Bool) (i : Int) : Bool :=
  if i < d then wave (p+i) else if i = d then !wave (p+d) else z (i-d)

private theorem at_launch (pos : 0 < d) (p : Int) (z : Int → Bool) :
    AtDistance (launch p d z) p d := by
  refine ⟨pos,?_,?_⟩
  · intro i _ h; simp [launch,h]
  · simp [launch]

private theorem tail (z : Int → Bool) (i : Int) (hi : 0 < i) :
    launch p d z (d+i) = z i := by
  simp [launch,show ¬(d:Int)+i < d by omega, show ¬(d:Int)+i = d by omega,
    show (d:Int)+i-d=i by omega]

private theorem mask_one (pos : 2 ≤ d) (q : (p+d)%5 = 2) (w : reach B = d+1)
    (b : B+3=3*d) : SharpAt p B := by
  refine ⟨_,_,d,d,at_launch (by omega) p (fun _ => false),
    at_launch (by omega) p (fun i => decide (i=1)),?_,?_,?_,?_⟩
  · intro i hi
    have h : i-d ≠ 1 := by omega
    simp [launch,h]
  · simp (disch:=decide) [w,tail]
  · simp +ground (disch:=decide) [time,weight,q,tail,clock] <;> (repeat' split) <;> omega
  · simp +ground (disch:=decide) [time,weight,q,tail,clock] <;> (repeat' split) <;> omega

private theorem mask_five (pos : 0 < d) (q : (p+d)%5 = 2) (w : reach B = d+5)
    (b : B=3*d+7) : SharpAt p B := by
  refine ⟨_,_,d,d,at_launch pos p (fun i => decide (i=1)),
    at_launch pos p (fun i => decide (i=1 ∨ i=5)),?_,?_,?_,?_⟩
  · intro i hi
    have h : i-d ≠ 5 := by omega
    simp [launch,h]
  · simp (disch:=decide) [w,tail]
  · simp +ground (disch:=decide) [time,weight,q,tail,clock] <;> (repeat' split) <;> omega
  · simp +ground (disch:=decide) [time,weight,q,tail,clock] <;> (repeat' split) <;> omega

private theorem direct (pos : 0 < d) (w : reach B = d)
    (h : ((p+d)%5=0 ∧ B+2=3*d) ∨ ((p+d)%5=4 ∧ B+4=3*d ∧ 2 ≤ d)) :
    SharpAt p B := by
  let s := launch p (d+1) (fun _ => false)
  let r := fun i : Int => if i = d then !wave (p+d) else s i
  have hs : AtDistance s p (d+1) := at_launch (by omega) p _
  refine ⟨r,s,d,d+1,⟨pos,?_,?_⟩,hs,?_,?_,?_,long (by omega)⟩
  · intro i lo hi
    have ne : i ≠ d := by omega
    simp only [r,ne,↓reduceIte]
    exact hs.2.1 _ lo (by omega)
  · simp [r]
  · intro i hi
    rw [w] at hi
    simp [r,hi]
  · simp [r,w,s,launch] <;> omega
  · rcases h with ⟨q,b⟩|⟨q,b,m⟩ <;> simp [time,weight,q,clock] <;> split <;> omega

/-- A change of the final bit alone can switch arrival at B to arrival
strictly later. Every earlier predicted event agrees. -/
theorem reach_necessary (pos : 0 < B) (ph : (p + 2*B)%5 = 1) :
    ∃ (r s : Int → Bool) (d e : Nat), AtDistance r p d ∧ AtDistance s p e ∧
      (∀ i : Int, i ≠ reach B → r i = s i) ∧
      r (reach B) ≠ s (reach B) ∧ time r 0 p d = B ∧ B < time s 0 p e := by
  have cases : B%3 = 0 ∨ B%3 = 1 ∨ B%3 = 2 := by omega
  rcases cases with h|h|h
  · apply mask_one (d:=B/3+1) <;> try simp [reach,h]
    all_goals omega
  · by_cases large : 10 ≤ B
    · apply mask_five (d:=B/3-2) <;> try simp [reach,h,large]
      all_goals omega
    · apply direct (d:=B/3+1)
      · omega
      · simp [reach,h,large]
      · left; omega
  · apply direct (d:=B/3+2)
    · omega
    · simp [reach,h]
    · right; omega

end Ruliology.CellularAutomata.Rule30EventWords.EastClock

module
public import Twins

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
open Rule30Jen Rule30Realization

private theorem constant_tail {y : Nat → Bool}
    (h : ∀ i, rule (y (i+1)) (y (i+2)) (y (i+3)) = false) :
    ∀ i, y (i+1) = y 1 := by
  have step (i) : y (i+1) = y (i+2) :=
    (by decide : ∀ a b c d : Bool, rule a b c = false → rule b c d = false → a=b)
    _ _ _ _ (h i) (h (i+1))
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact (step i).symm.trans ih

private theorem backWhite {x : East}
    (h : ∀ i, rule (x i) (x (i+1)) (x (i+2)) = false)
    (e : rule true (x 0) (x 1) = true) :
    x = fun _ => false := by
  funext i
  induction i with
  | zero => exact (by decide : ∀ a b : Bool, rule true a b = true → a = false) _ _ e
  | succ i ih =>
    exact (by decide : ∀ a b c : Bool, a=false → rule a b c=false → b=false)
      _ _ _ ih (h i)

private theorem backBlack {x : East}
    (h : ∀ i, rule (x i) (x (i+1)) (x (i+2)) = true)
    (e : rule true (x 0) (x 1) = false) :
    x = twin 1 ∨ x = twin 2 := by
  have per (i) : x (i+3) = x i := by
    exact (by decide : ∀ a b c d e f : Bool, rule a b c = true → rule b c d = true →
        rule c d e = true → rule d e f = true → d=a)
      _ _ _ _ _ _ (h i) (h (i+1)) (h (i+2)) (h (i+3))
  have init : (x 0 = true ∧ x 1 = false ∧ x 2 = false) ∨
      (x 0 = false ∧ x 1 = true ∧ x 2 = false) :=
    (by decide : ∀ a b c d : Bool, rule true a b = false → rule a b c = true →
      rule b c d = true →
      (a=true ∧ b=false ∧ c=false) ∨ (a=false ∧ b=true ∧ c=false))
    _ _ _ _ e (h 0) (h 1)
  have copy (r : Nat) (small : ∀ i < 3, x i = twin r i) : x = twin r := by
    funext i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases lt : i < 3
      · exact small i lt
      obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
      rw [per,ih k (by omega)]
      unfold twin
      rw [show (k+3+1)%3=(k+1)%3 by omega]
  rcases init with ⟨a,b,c⟩|⟨a,b,c⟩
  · left
    apply copy
    intro i lt
    have idx : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases idx with rfl|rfl|rfl <;> simp [a,b,c,twin]
  · right
    apply copy
    intro i lt
    have idx : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases idx with rfl|rfl|rfl <;> simp [a,b,c,twin]

/-- Exactly three right launches give the seed's entire second row. -/
theorem twoBack (x : East) : (∀ j, evol (launch x) 2 j = cell 2 j) ↔
    x = (fun _ => false) ∨ x = twin 1 ∨ x = twin 2 := by
  constructor
  · intro h
    let y (i : Nat) := evol (launch x) 1 ((i:Int)+1)
    have step (i : Nat) : rule (y (i+1)) (y (i+2)) (y (i+3)) = false := by
      have e := h ((i:Int)+3)
      rw [evol,show (i:Int)+3-1=(↑(i+1:Nat):Int)+1 by omega,
        show (i:Int)+3+1=(↑(i+3:Nat):Int)+1 by omega] at e
      have black (j : Int) (l : 2 ≤ j) : cell 1 j = false := by
        simp [cell,rule,show j-1≠0 by omega,show j≠0 by omega,show j+1≠0 by omega]
      have white : cell 2 ((i:Int)+3) = false := by
        rw [cell,black _ (by omega),black _ (by omega),black _ (by omega)]
        rfl
      rw [white,show (i:Int)+3=(↑(i+2:Nat):Int)+1 by omega] at e
      exact e
    have tail := constant_tail step
    have orth : rule (y 0) (y 1) (y 2) = true := h 2
    have first : rule true (x 0) (x 1) = y 0 := rfl
    have along (i : Nat) : rule (x i) (x (i+1)) (x (i+2)) = y 1 := by
      rw [← tail i]
      unfold y
      have atj (k : Nat) : launch x ((k:Int)+1) = x k := by
        simp [launch,show 0 < (k:Int)+1 by omega]
      rw [evol,evol,evol,evol,show (↑(i+1:Nat):Int)+1-1=(i:Int)+1 by omega,
        show (↑(i+1:Nat):Int)+1+1=(↑(i+2:Nat):Int)+1 by omega,atj,atj,atj]
    have eq : y 0 = !(y 1) := by
      rw [show y 2 = y 1 from tail 1] at orth
      exact (by decide : ∀ a b : Bool, rule a b b=true → a=(!b)) _ _ orth
    cases q : y 1 with
    | false => exact Or.inl (backWhite (fun i => (along i).trans q) (by rw [first,eq,q]; rfl))
    | true => exact Or.inr (backBlack (fun i => (along i).trans q) (by rw [first,eq,q]; rfl))
  · rintro (rfl|rfl|rfl)
    · have id : ∀ j, launch (fun _ => false) j = cell 0 j := by
        intro j
        unfold launch
        split
        · simp [cell,show j ≠ 0 by omega]
        · rfl
      intro j
      simp only [evol,id]
      rfl
    · exact coalesce (by decide) (by decide) 0
    · exact coalesce (by decide) (by decide) 0

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival

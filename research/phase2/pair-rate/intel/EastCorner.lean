import FlipRecord

/-! A four-input face with one triple and one singleton as pair-word
fibres. Set n=L-2 to include the two easternmost initial sites n+1,n+2. -/
namespace EastCorner
open FlipRecord (Row pairWord)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_rightmost_iff)
open Ruliology.CellularAutomata.Rule30Jen (rule)

def corner (n : Nat) (x : Row) (a b : Bool) (p : Int) : Bool :=
  if p=(n:Int)+1 then a else if p=(n:Int)+2 then b else x p

private theorem held (n : Nat) (x : Row) (a b : Bool) {p : Int} (hp : p≤n) :
    corner n x a b p = x p := by
  simp [corner,show p≠(n:Int)+1 by omega,show p≠(n:Int)+2 by omega]

private theorem after_one (x : Row) (s : Nat) (p : Int) :
    evol (evol x 1) s p = evol x (s+1) p := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
    change rule (evol (evol x 1) s (p-1)) (evol (evol x 1) s p) (evol (evol x 1) s (p+1)) = _
    rw [ih,ih,ih]; rfl

/-- A black cell at n masks the variable input immediately east of it. -/
theorem first_west (n : Nat) (x : Row) (black : x n=true) (a b : Bool) (p : Int) (hp : p≤n) :
    evol (corner n x a b) 1 p = evol x 1 p := by
  by_cases endAt : p=(n:Int)
  · subst p
    simp only [evol,rule,held n x a b (by omega : (n:Int)-1≤n),
      held n x a b (by omega : (n:Int)≤n),black,Bool.true_or]
  · apply evol_window
    intro q _ hi
    exact held n x a b (by omega)

/-- The last eastern input visible after one tick is the NOR of the two
free inputs, since its western neighbour was black. -/
theorem first_edge (n : Nat) (x : Row) (black : x n=true) (a b : Bool) :
    evol (corner n x a b) 1 ((n:Int)+1) = !(a||b) := by
  simp [evol,rule,corner,black,show (n:Int)≠(n:Int)+1 by omega,
    show (n:Int)≠(n:Int)+2 by omega,show (n:Int)+1+1=(n:Int)+2 by omega]

private theorem after_agree {x y : Row} {s : Nat} {p bound : Int}
    (inside : p+s≤bound) (same : ∀ q, q≤bound → evol x 1 q=evol y 1 q) :
    evol x (s+1) p=evol y (s+1) p := by
  rw [←after_one,←after_one]
  apply evol_window
  intro q _ hi
  exact same q (by omega)

/-- The entire western half has the same past for all four inputs through L-1. -/
theorem same_past (n : Nat) (x : Row) (black : x n=true) (a b c d : Bool)
    (s : Nat) (hs : s≤n+1) (p : Int) (hp : p≤0) :
    evol (corner n x a b) s p = evol (corner n x c d) s p := by
  cases s with
  | zero => exact (held n x a b (p:=p) (by omega)).trans (held n x c d (by omega)).symm
  | succ s =>
    exact after_agree (s:=s) (p:=p) (bound:=(n:Int)) (by omega)
      (fun q h => (first_west n x black a b q h).trans (first_west n x black c d q h).symm)

private theorem east_answer {n : Nat} {x : Row} (black : x n=true)
    (gates : ∀ s<n+1, evol x (s+1) ((n:Int)-s)=false) (a b c d : Bool)
    (diff : (a||b)≠(c||d)) :
    evol (corner n x c d) (n+2) 0 = !(evol (corner n x a b) (n+2) 0) := by
  let r := corner n x a b
  let z := corner n x c d
  have step (q : Int) (hq : q≤n) : evol z 1 q=evol r 1 q :=
    (first_west n x black c d q hq).trans (first_west n x black a b q hq).symm
  have hit : evol z 1 ((0:Int)+(n+1:Nat)) = !(evol r 1 ((0:Int)+(n+1:Nat))) := by
    change evol (corner n x c d) 1 _ = !(evol (corner n x a b) 1 _)
    rw [show (0:Int)+(n+1:Nat)=(n:Int)+1 by omega,first_edge n x black,
       first_edge n x black]
    cases h : (a||b) <;> cases k : (c||d) <;> simp_all
  have endFlip := (evol_flip_rightmost_iff (x:=evol r 1) (x':=evol z 1) (n+1) 0
    (fun q _ hi => step q (by omega)) hit).2 (by
      intro s hs
      rw [after_one,show (0:Int)+(n+1:Nat)-1-s=(n:Int)-s by omega]
      exact (after_agree (x:=r) (y:=x) (bound:=(n:Int)) (by omega) (first_west n x black a b)).trans (gates s hs))
  simpa only [after_one] using endFlip

/-- On the unmasked corner the observer distinguishes exactly 00 from
the three assignments 01,10,11, at every horizon L=n+2. -/
theorem split {n : Nat} {x : Row} (black : x n=true)
    (gates : ∀ s<n+1, evol x (s+1) ((n:Int)-s)=false) (a b c d : Bool) :
    pairWord (corner n x a b) (n+2) = pairWord (corner n x c d) (n+2) ↔ (a||b)=(c||d) := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro diff
    have h := congrArg Prod.snd (congrFun eq ⟨n+2,by omega⟩)
    change evol (corner n x a b) (n+2) 0 = evol (corner n x c d) (n+2) 0 at h
    have opposite := east_answer black gates a b c d diff
    rw [←h] at opposite
    cases ans : evol (corner n x a b) (n+2) 0 <;> simp [ans] at opposite
  · intro eq
    have same (q : Int) (hq : q≤(n:Int)+1) :
        evol (corner n x a b) 1 q=evol (corner n x c d) 1 q := by
      by_cases edge : q=(n:Int)+1
      · rw [edge,first_edge n x black,first_edge n x black,eq]
      · exact (first_west n x black a b q (by omega)).trans (first_west n x black c d q (by omega)).symm
    have triangle (s : Nat) (hs : s≤n+2) (p : Int) (hp : p≤0) :
        evol (corner n x a b) s p=evol (corner n x c d) s p := by
      cases s with
      | zero => exact same_past n x black a b c d 0 (by omega) p hp
      | succ s => exact after_agree (bound:=(n:Int)+1) (by omega) same
    funext s
    exact Prod.ext (triangle s.val (by omega) (-1) (by omega)) (triangle s.val (by omega) 0 (by omega))

private theorem all_black_decays (s : Nat) (p : Int) : evol (fun _ => true) (s+1) p = false := by
  induction s generalizing p with
  | zero => rfl
  | succ s ih =>
    change rule (evol (fun _ => true) (s+1) (p-1)) (evol (fun _ => true) (s+1) p) (evol (fun _ => true) (s+1) (p+1)) = _
    rw [ih,ih,ih]; rfl

/-- An explicit corner at every length, including L=2. With an all-black
background the first iterate is all white, giving the whole corridor. -/
theorem explicit_split (n : Nat) (a b c d : Bool) :
    pairWord (corner n (fun _ => true) a b) (n+2) = pairWord (corner n (fun _ => true) c d) (n+2)
      ↔ (a||b)=(c||d) :=
  split rfl (fun s _ => all_black_decays s _) a b c d

end EastCorner

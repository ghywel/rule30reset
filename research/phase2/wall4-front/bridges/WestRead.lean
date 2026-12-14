import Ruliology.CellularAutomata.Rule30PeriodTwo

/-!
Read the endpoint of an eight-step alternating stretch before advancing
the row. On a white tick the eastern input is a white-run length.
-/
namespace PhaseTwo.WestRead
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

def alt (t : Nat) (b : Bool) (n : Nat) : Prop :=
  ∀ j, j≤n → cell (t+j) 0 = xor b (decide (j%2=1))

private def back (c g : Nat → Bool) : Nat → Nat → Bool
  | 0,j => c j
  | 1,j => rule (c (j+1)) (c j) (g j)
  | d+2,j => rule (back c g (d+1) (j+1)) (back c g (d+1) j) (back c g d j)

private theorem valid (t : Nat) (c g : Nat → Bool)
    (hc : ∀ j, j≤8 → c j = cell (t+j) 0)
    (hg : ∀ j, j<8 → c j=false → g j = cell (t+j) 1) :
    ∀ d j, j+d≤8 → back c g d j = cell (t+j) (-(d:Int))
  | 0,j,h => hc j h
  | 1,j,h => by
    change rule _ _ _ = cell (t+j) (0-1)
    rw [cell_left,←hc j (by omega),Nat.add_assoc t j 1,←hc (j+1) (by omega)]
    cases e : c j
    · rw [hg j (by omega) e]; rfl
    · rfl
  | d+2,j,h => by
    rw [back,valid t c g hc hg (d+1) (j+1) (by omega),
      valid t c g hc hg (d+1) j (by omega),valid t c g hc hg d j (by omega),
      show -((d+2:Nat):Int) = -((d+1:Nat):Int)-1 by omega,cell_left,
      show -((d+1:Nat):Int)+1= -(d:Int) by omega,Nat.add_assoc t j 1]
    rfl

private def stream (a b c d : Bool) (j : Nat) :=
  match j/2 with | 0 => a | 1 => b | 2 => c | _ => d

private def clock (s e : Bool) (j : Nat) :=
  if j=8 then e else xor s (decide (j%2=1))

set_option maxHeartbeats 0 in
private theorem eight : ∀ s e a b c d : Bool,
    (a && b)=false → (b && c)=false → (c && d)=false →
    back (clock s e) (stream a b c d) 8 0 =
      xor (xor s e) (if s then xor c d else (b && d)) := by decide +kernel

theorem isolated {t : Nat} (h : cell t 0=false) (h' : cell (t+1) 0=true) :
    (cell t 1 && cell (t+2) 1)=false := by
  change (cell t 1 && rule (cell (t+1) 0) (rule (cell t 0) (cell t 1)
    (cell t 2)) (cell (t+1) 2))=false
  rw [h,h']
  cases cell t 1 <;> rfl

/-- On a white centre, only two eastern readings are needed after
checking the first seven changes. -/
theorem white {t : Nat} (h : alt t false 7) :
    cell t (-8) = xor (cell (t+8) 0) (cell (t+2) 1 && cell (t+6) 1) := by
  have h0 : cell t 0 = false := h 0 (by decide)
  have h1 : cell (t+1) 0 = true := h 1 (by decide)
  have h2 : cell (t+2) 0 = false := h 2 (by decide)
  have h3 : cell (t+3) 0 = true := h 3 (by decide)
  have h4 : cell (t+4) 0 = false := h 4 (by decide)
  have h5 : cell (t+5) 0 = true := h 5 (by decide)
  let c := clock false (cell (t+8) 0)
  let g := stream (cell t 1) (cell (t+2) 1) (cell (t+4) 1) (cell (t+6) 1)
  have hc (j : Nat) (l : j≤8) : c j = cell (t+j) 0 := by
    by_cases e : j=8
    · subst j; rfl
    · simp only [c,clock,e,ite_false]; exact (h j (by omega)).symm
  have hg (j : Nat) (l : j<8) : c j=false → g j = cell (t+j) 1 := by
    have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases v with h|h|h|h|h|h|h|h <;> subst j <;> simp [c,g,clock,stream]
  have eq := valid t c g hc hg 8 0 (by decide)
  have res := eight false (cell (t+8) 0) _ _ _ _ (isolated h0 h1) (isolated h2 h3) (isolated h4 h5)
  exact eq.symm.trans (by simpa [c,g] using res)

theorem black {t : Nat} (h : alt t true 7) :
    cell t (-8) = xor (!(cell (t+8) 0)) (xor (cell (t+5) 1) (cell (t+7) 1)) := by
  have h0 : cell (t+1) 0 = false := h 1 (by decide)
  have h1 : cell (t+2) 0 = true := h 2 (by decide)
  have h2 : cell (t+3) 0 = false := h 3 (by decide)
  have h3 : cell (t+4) 0 = true := h 4 (by decide)
  have h4 : cell (t+5) 0 = false := h 5 (by decide)
  have h5 : cell (t+6) 0 = true := h 6 (by decide)
  let c := clock true (cell (t+8) 0)
  let g := stream (cell (t+1) 1) (cell (t+3) 1) (cell (t+5) 1) (cell (t+7) 1)
  have hc (j : Nat) (l : j≤8) : c j = cell (t+j) 0 := by
    by_cases e : j=8
    · subst j; rfl
    · simp only [c,clock,e,ite_false]; exact (h j (by omega)).symm
  have hg (j : Nat) (l : j<8) : c j=false → g j = cell (t+j) 1 := by
    have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases v with h|h|h|h|h|h|h|h <;> subst j <;> simp [c,g,clock,stream]
  have eq := valid t c g hc hg 8 0 (by decide)
  have res := eight true (cell (t+8) 0) _ _ _ _ (isolated h0 h1) (isolated h2 h3) (isolated h4 h5)
  exact eq.symm.trans (by simpa [c,g] using res)

private def east (x : Nat → Bool) : Nat → Nat → Bool
  | 0,j => x j
  | n+1,0 => decide ((n+1)%2=1)
  | n+1,j+1 => rule (east x n j) (east x n (j+1)) (east x n (j+2))

private def start (a b c d e f g : Bool) : Nat → Bool
  | 0 => false | 1 => a | 2 => b | 3 => c | 4 => d | 5 => e | 6 => f | _ => g

private def run (a b c d e f g : Bool) := !(a || b || c || d || e) && (f || g)

set_option maxHeartbeats 0 in
private theorem formula : ∀ a b c d e f g : Bool,
    let x := start a b c d e f g
    (east x 2 1 && east x 6 1) = run a b c d e f g := by decide +kernel

private theorem eastCell {t : Nat} (h : alt t false 7) (x : Nat → Bool)
    (init : ∀ i : Nat, i≤7 → x i = cell t i) :
    ∀ n j : Nat, n+j≤7 → east x n j = cell (t+n) j
  | 0,j,l => init j (by omega)
  | n+1,0,l => by simpa [east] using (h (n+1) (by omega)).symm
  | n+1,j+1,l => by
    rw [east,eastCell h x init n j (by omega),eastCell h x init n (j+1) (by omega),
      eastCell h x init n (j+2) (by omega),← Nat.add_assoc,cell]
    rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

/-- Exactly five or six whites from site +1, checked on the starting row. -/
def fiveOrSix (t : Nat) :=
  run (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6) (cell t 7)

/-- If the seven earlier changes happened, the eighth fails exactly
when the western site and the eastern run test disagree. -/
theorem eighth {t : Nat} (h : alt t false 7) :
    cell (t+8) 0 = xor (cell t (-8)) (fiveOrSix t) := by
  let x := start (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6) (cell t 7)
  have init (i : Nat) (l : i≤7) : x i = cell t i := by
    have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases v with p|p|p|p|p|p|p|p <;> subst i
    · exact (h 0 (by decide)).symm
    all_goals rfl
  have z : (east x 2 1 && east x 6 1)=fiveOrSix t := formula _ _ _ _ _ _ _
  rw [eastCell h x init 2 1 (by decide),eastCell h x init 6 1 (by decide)] at z
  change (cell (t+2) 1 && cell (t+6) 1)=fiveOrSix t at z
  rw [white h,z]
  cases cell (t+8) 0 <;> cases fiveOrSix t <;> rfl

def K (t : Nat) := !cell t 0 && cell t 1
def H (t : Nat) := cell t (-8)

private def code (a b c d : Bool) := (a && c) || xor b d

private theorem shift {t n : Nat} {b : Bool} (h : alt t b (n+1)) : alt (t+1) (!b) n := by
  intro j l
  rw [show t+1+j=t+(j+1) by omega,h _ (by omega)]
  rcases Nat.mod_two_eq_zero_or_one j with p|p
  · simp [p,show (j+1)%2=1 by omega]
  · simp [p,show (j+1)%2=0 by omega]

private theorem code8 {t : Nat} {b : Bool} (h : alt t b 8) :
    H t = code (K (t+2)) (K (t+5)) (K (t+6)) (K (t+7)) := by
  have z : alt t b 7 := fun j l => h j (by omega)
  unfold H code K
  cases b
  · rw [white z,h 2 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]
    simp
  · rw [black z,h 2 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]
    simp

private theorem limits {t : Nat} {b : Bool} (h : alt t b 11) (j : Nat) (l : j≤9) :
    (K (t+j) && (K (t+(j+1)) || K (t+(j+2))))=false := by
  have y := h j (by omega)
  have z := h (j+1) (by omega)
  have q : cell (t+(j+1)) 0 = !cell (t+j) 0 := by
    rw [z,y]
    rcases Nat.mod_two_eq_zero_or_one j with p|p
    · simp [p,show (j+1)%2=1 by omega]
    · simp [p,show (j+1)%2=0 by omega]
  unfold K
  rw [q]
  cases e : cell (t+j) 0
  · have a := isolated e (by rw [Nat.add_assoc,q,e];rfl)
    cases k : cell (t+j) 1
    · rfl
    · rw [k] at a
      have off : cell (t+(j+2)) 1=false := a
      simp [off]
  · rfl

def forbidden (a b c d : Bool) :=
  (b && c && (a == d)) || (a && d && !b && !c)

set_option maxHeartbeats 0 in
private theorem four : ∀ a b c d e f g h i : Bool,
    (a && (b||c))=false → (b && (c||d))=false → (c && (d||e))=false →
    (d && (e||f))=false → (e && (f||g))=false → (f && (g||h))=false →
    (g && (h||i))=false → (h && i)=false →
    ((a || c || e || g || i) = false ∨ (b || d || f || h) = false) →
    let p := code a d e f
    let q := code b e f g
    let r := code c f g h
    let s := code d g h i
    forbidden p q r s = false ∧ f = (p && r && !s) := by decide +kernel

/-- Neither the decoder nor the three forbidden words require the observer
to know the starting phase. They use only the four sites in column -8. -/
theorem decoder {t : Nat} {b : Bool} (h : alt t b 11) :
    forbidden (H t) (H (t+1)) (H (t+2)) (H (t+3)) = false ∧
    K (t+7) = (H t && H (t+2) && !H (t+3)) := by
  have cut {u : Nat} {c : Bool} {n : Nat} (z : alt u c n) (l : 8≤n) :
      alt u c 8 := fun j k => z _ (by omega)
  rw [code8 (cut h (by decide)),code8 (cut (shift h) (by decide)),
    code8 (cut (shift (shift h)) (by decide)),code8 (shift (shift (shift h)))]
  have endPair : (K (t+9) && K (t+10))=false := by
    have a := limits h 9 (by decide)
    cases b1 : K (t+9) <;> cases b2 : K (t+10) <;> try rfl
    simp [b1,b2] at a
  have phase : (K (t+2) || K (t+4) || K (t+6) || K (t+8) || K (t+10)) = false ∨
      (K (t+3) || K (t+5) || K (t+7) || K (t+9)) = false := by
    cases b
    · right
      unfold K
      rw [h 3 (by decide),h 5 (by decide),h 7 (by decide),h 9 (by decide)]
      rfl
    · left
      unfold K
      rw [h 2 (by decide),h 4 (by decide),h 6 (by decide),h 8 (by decide),h 10 (by decide)]
      rfl
  exact four _ _ _ _ _ _ _ _ _ (limits h 2 (by decide)) (limits h 3 (by decide))
    (limits h 4 (by decide)) (limits h 5 (by decide)) (limits h 6 (by decide))
    (limits h 7 (by decide)) (limits h 8 (by decide)) endPair phase

end PhaseTwo.WestRead

module

public import Back
public import Ruliology.CellularAutomata.Rule30ForcingWords
public import Ruliology.CellularAutomata.Rule30WhitePulse

/-!
# No cancellation of boundary defects across all free suffixes

The east of the row at K+j suffices for the converse. The witnesses are two
initial easts with a common prescribed centre, realized by choosing their wests.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords

def Black (x : Row) (K : Nat) := ∀ s, s < K → evol x s 0 = true

/-- It suffices to require that equal suffixes determine the east. -/
def Determines (K j : Nat) : Prop :=
  ∀ x y, Black x K → Black y K →
    (∀ i, i < 2*j+1 → evol x (K+i) 0 = evol y (K+i) 0) →
    ∀ i : Nat, i ≤ j → evol x (K+j) i = evol y (K+j) i

/-- Histories with the same initial east and same readings before K agree
strictly ahead of the light ray from the first free reading. -/
theorem ahead {x y : Row} {K : Nat}
    (e : ∀ p, 1 ≤ p → x p = y p)
    (c : ∀ s, s < K → evol x s 0 = evol y s 0) :
    ∀ (s : Nat) (p : Int), 0 ≤ p → (s:Int) < K+p → evol x s p = evol y s p := by
  intro s
  induction s with
  | zero =>
    intro p hp h
    by_cases a : p = 0
    · subst p; exact c 0 (by omega)
    · exact e p (by omega)
  | succ s ih =>
    intro p hp h
    by_cases a : p = 0
    · subst p; exact c _ (by omega)
    rw [evol,evol,ih (p-1) (by omega) (by omega),ih p hp (by omega),ih (p+1) (by omega) (by omega)]

private theorem change_ray {x y : Row} {K : Nat}
    (e : ∀ p, 1 ≤ p → x p = y p)
    (c : ∀ s, s < K → evol x s 0 = evol y s 0)
    (b : evol x K 0 = !evol y K 0) :
    ∀ i : Nat, evol x (K+i) i = !evol y (K+i) i := by
  intro i
  induction i with
  | zero => exact b
  | succ i ih =>
    rw [← Nat.add_assoc,evol,evol,show ((i+1:Nat):Int)-1 = i by omega,ih,
      ahead e c (K+i) (i+1:Nat) (by omega) (by omega),
      ahead e c (K+i) ((i+1:Nat)+1 : Int) (by omega) (by omega)]
    exact Rule30LightCone.rule_flip_left _ _ _

private def fill (K : Nat) (w : Nat → Bool) (s : Nat) : Bool :=
  if s < K then true else w (s-K)

private def row (x : Row) (K : Nat) (w : Nat → Bool) := conf x (fill K w)

private theorem dark (x : Row) (K : Nat) (w : Nat → Bool) : Black (row x K w) K := by
  intro s hs
  rw [row,(realize _ _).2]
  simp [fill,hs]

private theorem probe (x : Row) (K t i : Nat) (h : i < t) (w : Nat → Bool) :
    let v := fun n => if n = t-i-1 then !w n else w n
    evol (row x K v) (K+t) (i+1) = !evol (row x K w) (K+t) (i+1) ∧
    evol (row x K v) (K+t) (i+2) = evol (row x K w) (K+t) (i+2) := by
  intro v
  have e : ∀ p, 1 ≤ p → row x K v p = row x K w p :=
    fun p hp => ((realize x _).1 p hp).trans ((realize x _).1 p hp).symm
  have c : ∀ s, s < K+(t-i-1) → evol (row x K v) s 0 = evol (row x K w) s 0 := by
    intro s hs
    rw [row,row,(realize _ _).2,(realize _ _).2]
    by_cases a : s < K
    · simp [fill,a]
    · simp [fill,v,a,show s-K ≠ t-i-1 by omega]
  have b : evol (row x K v) (K+(t-i-1)) 0 = !evol (row x K w) (K+(t-i-1)) 0 := by
    rw [row,row,(realize _ _).2,(realize _ _).2]
    simp [fill,v,show ¬ K+(t-i-1)<K by omega]
  refine ⟨?_,ahead e c _ _ (by omega) (by omega)⟩
  have r := change_ray e c b (i+1)
  rwa [show K+(t-i-1)+(i+1) = K+t by omega, Int.natCast_add, Int.natCast_one] at r

private def same (x y : Row) (K t : Nat) :=
  ∀ w i, i ≤ t → evol (row x K w) (K+t) i = evol (row y K w) (K+t) i

private theorem undo (x y : Row) {K t : Nat} (h : same x y K (t+1)) :
    same x y K t ∧
    (1 ≤ t → ∀ w, evol (row x K w) (K+t) (t+1) = evol (row y K w) (K+t) (t+1)) ∧
    (∀ w, (evol (row x K w) (K+t) (t+1) || evol (row x K w) (K+t) (t+2)) =
      (evol (row y K w) (K+t) (t+1) || evol (row y K w) (K+t) (t+2))) := by
  apply back t (fun w => evol (row x K w) (K+t)) (fun w => evol (row y K w) (K+t))
  · intro w
    exact ((realize x _).2 _).trans ((realize y _).2 _).symm
  · intro w i hi
    have a := h w (i+1) (by omega)
    rw [← Nat.add_assoc, evol, evol] at a
    push_cast at a
    rwa [show (i:Int)+1-1=i by omega, show (i:Int)+1+1=i+2 by omega] at a
  · intro w i hi
    exact ⟨_,(probe x K t i hi w).1,(probe y K t i hi w).1,
      (probe x K t i hi w).2,(probe y K t i hi w).2⟩

/-- Even one failed boundary condition admits two easts and a common
infinite centre which separate in the eastern patch. -/
theorem necessary {K j : Nat} (h : Determines K j) (x : Row) (hx : Black x K)
    (t : Nat) (ht : t < j) :
    (1 ≤ t → evol x (K+t) (t+1) = decide (t%2 = 1)) ∧
    (evol x (K+t) (t+1) || evol x (K+t) (t+2)) = true := by
  let y := Rule30WhitePulse.stripe 1
  have top : same x y K j := by
    intro w
    exact h _ _ (dark x K w) (dark y K w)
      (fun s _ => ((realize x _).2 _).trans ((realize y _).2 _).symm)
  have below : ∀ d, d ≤ j → same x y K (j-d) := by
    intro d
    induction d with
    | zero => exact fun _ => top
    | succ d ih =>
      intro hd
      apply (undo x y _).1
      rw [show j-(d+1)+1=j-d by omega]
      exact ih (by omega)
  have s : same x y K (t+1) := by
    have b := below (j-(t+1)) (by omega)
    rwa [show j-(j-(t+1)) = t+1 by omega] at b
  let w := fun _ : Nat => true
  have compare (z : Row) (a : Black z K) (p : Int) (hp : (t:Int)<p) :
      evol (row z K w) (K+t) p = evol z (K+t) p :=
    ahead (K:=K) (fun q hq => (realize z _).1 q hq)
      (fun i hi => (dark z K w i hi).trans (a i hi).symm) _ _ (by omega) (by omega)
  have hy : Black y K := by
    intro i _
    unfold y
    rw [Rule30WhitePulse.evol_stripe]
    decide
  obtain ⟨_,b,g⟩ := undo x y s
  have u := g w
  rw [compare x hx _ (by omega),compare x hx _ (by omega),
    compare y hy _ (by omega),compare y hy _ (by omega)] at u
  constructor
  · intro pos
    have e := b pos w
    rw [compare x hx _ (by omega),compare y hy _ (by omega)] at e
    rw [e]
    unfold y
    rw [Rule30WhitePulse.evol_stripe]
    unfold Rule30WhitePulse.stripe
    simp; omega
  · rw [u]
    unfold y
    rw [Rule30WhitePulse.evol_stripe,Rule30WhitePulse.evol_stripe]
    simp [Rule30WhitePulse.stripe]
    omega

end Ruliology.CellularAutomata.Rule30SharpPrefix

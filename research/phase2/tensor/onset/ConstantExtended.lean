module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing

/-!
# The cost of settling to a constant

With the initial rightmost black at 0, eventual constancy at the centre
is equivalent to an appropriate checkerboard on the initial far west.
The bounds combine Cappallo's four-site inverse and Quint's speed-2/9
invasion. Neither implies the corresponding criterion for longer periods.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ConstantEntry
open Rule30Jen Rule30Realization Rule30CheckerboardLock Rule30MultiStrainHealing

abbrev Row := Int → Bool

def Settled (x : Row) (b : Bool) (T : Nat) : Prop :=
  ∀ t, T ≤ t → evol x t 0 = b

def Pattern (x : Row) (b : Bool) (D : Nat) : Prop :=
  ∀ r : Nat, D ≤ r → x (-(r:Int)) = cb ((b.toNat:Int)-r)

def Tip (x : Row) : Prop := x 0 = true ∧ ∀ i, 0 < i → x i = false

private def aligned (x : Row) (b : Bool) : Row :=
  fun j => x (j-b.toNat)

private theorem shift (x : Row) (b : Bool) (t : Nat) :
    ∀ i, evol (aligned x b) t i = evol x t (i-b.toNat) := by
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    rw [evol,evol,ih,ih,ih,
      show i-1-(b.toNat:Int)=i-b.toNat-1 by omega,
      show i+1-(b.toNat:Int)=i-b.toNat+1 by omega]

private theorem cb_alt (j : Int) : cb j = altZ j := by
  apply Bool.eq_iff_iff.mpr
  simp [cb,altZ]

/-- A sufficiently long initial alternating half-line suffices. The rest
of the starting row is arbitrary. -/
theorem settles {x : Row} {b : Bool} {D : Nat} (pat : Pattern x b D) :
    Settled x b (9*((D+2-b.toNat)/2)) := by
  let r := (D+2-b.toNat)/2
  let m := 1-(r:Int)
  have h (j : Int) (l : j < 2*m) : aligned x b j = altZ j := by
    have h1 : D ≤ ((b.toNat:Int)-j).toNat := by unfold m r at l; omega
    have h2 := pat _ h1
    rw [show -(((((b.toNat:Int)-j).toNat):Int))=j-b.toNat by omega,
      show (b.toNat:Int)-↑((b.toNat:Int)-j).toNat=j by omega] at h2
    exact h2.trans (cb_alt _)
  intro t l
  have eq := evol_altZ_shield_and_two_ninths_invasion.2 m (aligned x b) h r t l
    (b.toNat:Int) (by unfold m; cases b <;> simp <;> omega)
  rw [shift,Int.sub_self,← cb_alt] at eq
  exact eq.trans (by cases b <;> decide)

private theorem edge {x : Row} (h : Tip x) (t : Nat) :
    evol x t t = true ∧ ∀ i : Int, (t:Int) < i → evol x t i = false := by
  induction t with
  | zero => exact h
  | succ t ih =>
    constructor
    · rw [evol,show ((t+1:Nat):Int)-1=t by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    · intro i l
      rw [evol,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

private theorem white {x : Row} {T : Nat} (h : Tip x) (lock : Settled x false T) :
    ∀ t, 2*T-1 ≤ t → evol x t 1 = true := by
  have pos : 0<T := by
    by_cases z : T = 0
    · have f := lock 0 (by omega)
      exact False.elim ((by decide : true ≠ false) (h.1.symm.trans f))
    omega
  have prop (t : Nat) (l : T ≤ t) :
      evol x (t+1) 1 = (evol x t 1 || evol x t 2) := by
    rw [evol,show (1:Int)-1=0 by decide,lock _ l]
    exact (by decide : ∀ a b, rule false a b = (a || b)) _ _
  have fixed (t : Nat) (l : T ≤ t) (e : evol x t 1 = true) :
      ∀ u, t ≤ u → evol x u 1 = true := by
    intro u a
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases v : t ≤ u
      · rw [prop _ (by omega),ih v]; rfl
      rwa [show u+1=t by omega]
  intro t late
  by_cases b : evol x t 1 = true
  · exact b
  have wedge (r u : Nat) (l : T ≤ u) (k : u+r ≤ t) :
      evol x u ((r:Int)+1) = false := by
    induction r using Nat.strongRecOn generalizing u with
    | ind r ih =>
      cases r with
      | zero =>
        cases g : evol x u 1 with
        | true => exact False.elim (b (fixed u l g t (by omega)))
        | false => exact g
      | succ r =>
        have middle := ih r (by omega) u l (by omega)
        have next := ih r (by omega) (u+1) (by omega) (by omega)
        have left : evol x u ((r:Int)+1-1) = false := by
          by_cases rz : r = 0
          · rw [show (r:Int)+1-1=0 by omega]
            exact lock u l
          rw [show (r:Int)+1-1=((r-1:Nat):Int)+1 by omega]
          exact ih (r-1) (by omega) u l (by omega)
        rw [evol,middle,left,(by decide : ∀ v, rule false false v = v)] at next
        rw [show ((r+1:Nat):Int)+1=(r:Int)+1+1 by omega]
        exact next
  have endw := wedge (T-1) T (by omega) (by omega)
  rw [show ((T-1:Nat):Int)+1=T by omega,(edge h T).1] at endw
  contradiction

private theorem strip {x : Row} {S : Nat}
    (pair : ∀ t, S ≤ t → evol x t 0 = false ∧ evol x t 1 = true) :
    ∀ j : Int, j ≤ 1 → evol x S j = cb j := by
  have walk (n t : Nat) (l : S ≤ t) :
      evol x t (1-n) = cb (1-n) ∧ evol x t (1-n-1) = cb (1-n-1) := by
    induction n generalizing t with
    | zero =>
      obtain ⟨a,b⟩ := pair t l
      exact ⟨b,a⟩
    | succ n ih =>
      have a := ih t l
      have b := ih (t+1) (by omega)
      rw [show (1:Int)-↑(n+1:Nat)=1-n-1 by omega]
      refine ⟨a.2,?_⟩
      have old := b.2
      rw [evol,show (1:Int)-n-1+1=1-n by omega,a.1,a.2,cb_sub_one] at old
      rw [cb_sub_one,cb_sub_one]
      exact (by decide : ∀ d b, rule d (!b) b = (!b) → d = !(!b)) _ _ old
  intro j u
  have f := (walk (1-j).toNat S (by omega)).1
  rwa [show (1:Int)-↑(1-j).toNat = j by omega] at f

private theorem inverse {x : Row} {S : Nat}
    (pair : ∀ t, S ≤ t → evol x t 0 = false ∧ evol x t 1 = true) :
    ∀ j : Int, j + 4*S ≤ 1 → x j = cb j := by
  have back (s : Nat) (l : s ≤ S) :
      ∀ j : Int, j + 4*s ≤ 1 → evol x (S-s) j = cb j := by
    induction s with
    | zero =>
      intro j u
      exact strip pair j (by omega)
    | succ s ih =>
      intro j u
      apply pre_clean_cell (evol x (S-(s+1))) (evol x (S-s)) j
      · rw [show S-s=S-(s+1)+1 by omega]
        exact (preAll_evol _ _).pre _
      exact fun i _ v => ih (by omega) i (by omega)
  intro j u
  have a := back S (by omega) j u
  rw [Nat.sub_self] at a
  exact a

/-- Settling to black from T forces an initial checkerboard at
all distances r ≥ 4T. The east is unrestricted. -/
theorem black {x : Row} {T : Nat} (h : Settled x true T) :
    Pattern x true (4*T) := by
  have pair (t : Nat) (l : T ≤ t) :
      evol (aligned x true) t 0 = false ∧ evol (aligned x true) t 1 = true := by
    rw [shift,shift]
    refine ⟨?_,h t l⟩
    have a := h (t+1) (by omega)
    rw [evol,h _ l] at a
    exact (by decide : ∀ c d, rule c true d = true → c = false) _ _ a
  intro r u
  have e := inverse pair (1-r) (by omega)
  unfold aligned at e
  rw [show (1:Int)-r-true.toNat = -r by simp; omega] at e
  exact e

/-- When the rightmost black starts at the centre, settling to white
from T forces the opposite checkerboard beyond distance 8T−5. -/
theorem whiteTail {x : Row} {T : Nat} (h : Tip x) (a : Settled x false T) :
    Pattern x false (8*T-5) := by
  have pos : 0<T := by
    by_cases z : T = 0
    · exact False.elim ((by decide : true ≠ false) (h.1.symm.trans (a 0 (by omega))))
    omega
  have pair (t : Nat) (l : 2*T-1 ≤ t) :
      evol x t 0 = false ∧ evol x t 1 = true :=
    ⟨a t (by omega), white h a t l⟩
  intro r u
  rw [show (false.toNat:Int)-r = -r by simp]
  exact inverse pair _ (by omega)

/-- Among rows with the rightmost black initially at zero, the centre
settles to b iff the far western tail is the checkerboard with phase b. -/
theorem criterion {x : Row} (h : Tip x) (b : Bool) :
    (∃ T, Settled x b T) ↔ ∃ D, Pattern x b D := by
  constructor
  · rintro ⟨T,a⟩
    cases b with
    | false => exact ⟨_,whiteTail h a⟩
    | true => exact ⟨_,black a⟩
  · rintro ⟨D,a⟩
    exact ⟨_,settles a⟩

private theorem blank {x : Row} {T : Nat} (a : Settled x false T)
    (east : ∀ t, T ≤ t → evol x t 1 = false) : ∀ j, evol x T j = false := by
  have cone (n t : Nat) (l : T ≤ t) :
      ∀ j : Int, -(n:Int) ≤ j → j ≤ 1+n → evol x t j = false := by
    induction n generalizing t with
    | zero =>
      intro j lo hi
      have h : j=0 ∨ j=1 := by omega
      rcases h with rfl|rfl
      · exact a _ l
      · exact east _ l
    | succ n ih =>
      intro j lo hi
      by_cases left : j < -(n:Int)
      · have old := ih (t+1) (by omega) (j+1) (by omega) (by omega)
        rw [evol,show j+1-1=j by omega,ih t l (j+1) (by omega) (by omega),
          ih t l (j+1+1) (by omega) (by omega)] at old
        exact (by decide : ∀ b, rule b false false = false → b = false) _ old
      by_cases right : 1+(n:Int) < j
      · have old := ih (t+1) (by omega) (j-1) (by omega) (by omega)
        rw [evol,show j-1+1=j by omega,ih t l (j-1) (by omega) (by omega),
          ih t l (j-1-1) (by omega) (by omega)] at old
        exact (by decide : ∀ b, rule false false b = false → b = false) _ old
      exact ih t l j (by omega) (by omega)
  intro j
  exact cone (j.toNat+(-j).toNat) T (by omega) j (by omega) (by omega)

/-- Dropping all restrictions on the starting row adds exactly one
possibility, a white centre after complete extinction. -/
theorem allRows (x : Row) (b : Bool) :
    (∃ T, Settled x b T) ↔
      (∃ D, Pattern x b D) ∨ (b = false ∧ ∃ T, ∀ j, evol x T j = false) := by
  constructor
  · rintro ⟨T,a⟩
    cases b with
    | true => exact Or.inl ⟨_,black a⟩
    | false =>
      by_cases z : ∃ S, T ≤ S ∧ evol x S 1 = true
      · obtain ⟨S,l,e⟩ := z
        have pair (t : Nat) (h : S ≤ t) : evol x t 0 = false ∧ evol x t 1 = true := by
          refine ⟨a _ (by omega),?_⟩
          induction t with
          | zero => rwa [show 0=S by omega]
          | succ t ih =>
            by_cases u : S ≤ t
            · rw [evol,show (1:Int)-1=0 by decide,a t (by omega),ih u]
              rfl
            rwa [show t+1=S by omega]
        left
        refine ⟨4*S,?_⟩
        intro r h
        rw [show (false.toNat:Int)-r = -r by simp]
        exact inverse pair _ (by omega)
      right
      refine ⟨rfl,T,blank a ?_⟩
      intro t h
      cases g : evol x t 1 with
      | true => exact False.elim (z ⟨t,h,g⟩)
      | false => rfl
  · rintro (⟨D,p⟩|⟨rfl,T,h⟩)
    · exact ⟨_,settles p⟩
    have empty (n : Nat) : ∀ j, evol x (T+n) j = false := by
      induction n with
      | zero => exact h
      | succ n ih =>
        intro j
        rw [Nat.add_succ,evol,ih,ih,ih]
        rfl
    refine ⟨T,?_⟩
    intro t l
    rw [show t=T+(t-T) by omega]
    exact empty _ _

end Ruliology.CellularAutomata.Rule30ConstantEntry

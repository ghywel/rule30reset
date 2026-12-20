module
public import Forcing

/-! Separate the unlimited claims from the two finite strip certificates. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastWord
open Rule30Jen Rule30GapFive Rule30PeriodTwoWidth13

def Empty (a len : Nat) : Prop :=
  ∀ t, a ≤ t → t+15 < a+len → ¬ Reads t

def Holes : Prop := ∀ N, ∃ a, N ≤ a ∧ Empty a (a+184)

def PeriodTwo : Prop :=
  ∃ T, ∀ t, T ≤ t → Rule30Prize.center (t+2) = Rule30Prize.center t

theorem excludes (h : Holes) : ¬ PeriodTwo := by
  rintro ⟨T,hp⟩
  obtain ⟨s,hc⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨b,_,hit⟩ := marker_deadline (T:=s) hc
  obtain ⟨a,ha,empty⟩ := h b
  obtain ⟨t,lo,hi,r⟩ := hit a ha
  exact empty t lo (by omega) r

open Classical in
noncomputable def tally (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => tally p n + if p n then 1 else 0

theorem silent {p : Nat → Prop} {a n : Nat} (h : ∀ t, a ≤ t → t < a+n → ¬ p t) :
    tally p (a+n) = tally p a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,tally,ite_eq_right (h (a+n) (by omega) (by omega)),Nat.add_zero]
    exact ih (fun t ht hi => h t ht (by omega))

theorem plateau {a : Nat} (h : Empty a (a+184)) :
    tally Reads (2*a) = tally Reads a ∧ tally Driver (2*a) = tally Driver a := by
  rw [Nat.two_mul]
  exact ⟨silent fun t ht hi => h t ht (by omega),
    silent fun t ht hi d => h (t+38) (by omega) (by omega) (forced d).1⟩

/-- Every positive limiting frequency eventually lies in such a rational band.
This weaker condition suffices even when a limit has not been established. -/
def Band (p : Nat → Prop) : Prop :=
  ∃ lo hi q N : Nat, hi < 2*lo ∧ ∀ n, N ≤ n →
    lo*n ≤ q*tally p n ∧ q*tally p n ≤ hi*n

theorem no_band (holes : Holes) : ¬ Band Reads ∧ ¬ Band Driver := by
  have aux (p : Nat → Prop)
      (flat : ∀ a, Empty a (a+184) → tally p (2*a) = tally p a) : ¬ Band p := by
    rintro ⟨lo,hi,q,N,lt,law⟩
    obtain ⟨a,ha,h⟩ := holes (N+1)
    have first := (law a (by omega)).2
    have last := (law (2*a) (by omega)).1
    rw [flat _ h,← Nat.mul_assoc,Nat.mul_comm lo 2] at last
    exact Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < a)) (Nat.le_trans last first)
  exact ⟨aux Reads (fun _ e => (plateau e).1),aux Driver (fun _ e => (plateau e).2)⟩

/-- Start of a gap of five white-centre samples. -/
def Mark (T i : Nat) : Prop := Gap pulses (T+2*i+1)

open Classical in
noncomputable def cost (T i : Nat) : Nat := if Mark T i then 1 else 0

/-- This is the precise interface supplied by the external finite checks.
It is not asserted as a Lean theorem. -/
def Budget (T q B : Nat) : Prop :=
  ∃ N, ∃ v : Nat → Nat, ∀ i, N ≤ i →
    v i ≤ B ∧ v (i+1)+1 ≤ v i + q*cost T i

theorem charged {T q B : Nat} (c : Budget T q B) :
    ∃ N, ∀ i, N ≤ i → ∀ n, n ≤ B + q * (tally (Mark T) (i+n) - tally (Mark T) i) := by
  obtain ⟨N,v,law⟩ := c
  refine ⟨N, fun i hi n => ?_⟩
  have aux : v (i+n)+n ≤ v i + q * (tally (Mark T) (i+n) - tally (Mark T) i) ∧
      tally (Mark T) i ≤ tally (Mark T) (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := (law (i+n) (by omega)).2
      rw [show i+(n+1)=i+n+1 by omega, tally]
      change _ ≤ _ + q * (tally (Mark T) (i+n) + cost T (i+n) - _) ∧ _
      rw [show tally (Mark T) (i+n) + cost T (i+n) - tally (Mark T) i =
        (tally (Mark T) (i+n) - tally (Mark T) i) + cost T (i+n) by omega,Nat.mul_add]
      unfold cost at *
      omega
  have h := (law i hi).1
  omega

theorem window121 {T : Nat} (clock : AltFrom T) (c : Budget T 53 52) :
    ∃ N, ∀ a, N ≤ a → ¬ Empty a 121 := by
  obtain ⟨N,law⟩ := charged c
  refine ⟨T+2*N+4, fun a ha empty => ?_⟩
  let i := (a+3-T)/2
  have first : a+3 ≤ T+2*i+1 ∧ T+2*i+1 ≤ a+4 := by unfold i; omega
  have h := law i (by unfold i; omega) 53
  have eq : tally (Mark T) (i+53) = tally (Mark T) i := by
    apply silent
    intro j lo hi hit
    let t := T+2*j+1
    have r : Reads (t-4+1) := by
      apply readMarker clock (by unfold t; omega)
      rw [show t-4+4=t by unfold t; omega]
      exact hit
    exact empty _ (by unfold t; omega) (by unfold t; omega) r
  omega

theorem fixed_excludes
    (input : ∀ T, AltFrom T → Budget T 53 52)
    (empty : ∀ N, ∃ a, N ≤ a ∧ Empty a 121) : ¬ PeriodTwo := by
  rintro ⟨T,hp⟩
  obtain ⟨s,hc⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨N,law⟩ := window121 hc (input s hc)
  obtain ⟨a,ha,h⟩ := empty N
  exact law a ha h

end Ruliology.CellularAutomata.Rule30EastWord

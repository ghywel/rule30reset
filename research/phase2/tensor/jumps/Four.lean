module
public import Seven
public import Ruliology.CellularAutomata.Rule30UniformEntry
import all Seven

/-!
# Nine or ten recurrent eastern four-letter words under centre alternation

The 16-letter marker forces nine different four-letter words.
The only other word that can recur arbitrarily late is 1100.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GapFive
open Rule30Jen Rule30PeriodTwo Rule30PeriodTwoWidth13

def Four (x y z w : Bool) (t : Nat) : Prop :=
  cell t 1=x ∧ cell (t+1) 1=y ∧ cell (t+2) 1=z ∧ cell (t+3) 1=w

def Again (x y z w : Bool) : Prop := ∀ a, ∃ t, a ≤ t ∧ Four x y z w t

/-- The nine distinct four-letter words inside the marker. -/
def Nine (x y z w : Bool) : Prop :=
  [x,y,z,w] ∈ [[true,false,false,true],[false,false,true,true],
    [false,true,true,false],[true,true,false,true],[true,false,true,false],
    [false,true,false,false],[true,false,false,false],[false,false,false,true],
    [false,false,true,false]]

private theorem review : ∀ x y z w : Bool, Nine x y z w →
    ∃ j : Fin 13, marker[j.val]?=some x ∧ marker[j.val+1]?=some y ∧
        marker[j.val+2]?=some z ∧ marker[j.val+3]?=some w := by
  unfold Nine
  decide +kernel

theorem nine_deadline {T : Nat} (clock : AltFrom T) :
    ∃ b, T ≤ b ∧ ∀ a, b ≤ a → ∀ x y z w : Bool, Nine x y z w →
      ∃ t, a ≤ t ∧ t+3 < 2*a+111 ∧ Four x y z w t := by
  obtain ⟨b,hb,hit⟩ := marker_deadline clock
  refine ⟨b,hb,fun a ha x y z w ok => ?_⟩
  obtain ⟨r,lo,hi,read⟩ := hit a ha
  obtain ⟨j,e,f,g,h⟩ := review x y z w ok
  have get (i : Nat) (small : i < 16) : marker[i]?=some (cell (r+i) 1) := by
    unfold Reads at read
    rw [← read,List.getElem?_map,List.getElem?_range small]
    rfl
  rw [get _ (by omega)] at e f g h
  refine ⟨r+j.val,by omega,by omega,Option.some.inj e, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc]; exact Option.some.inj f
  · rw [Nat.add_assoc]; exact Option.some.inj g
  · rw [Nat.add_assoc]; exact Option.some.inj h

private theorem no0000 {T t : Nat} (clock : AltFrom T) (ht : T < t) :
    ¬Four false false false false t := by
  rintro ⟨a,b,c,d⟩
  cases w : cell t 0 with
  | false => exact no_AA t (fun i _ => phases clock (by omega) w i) ⟨a,b,c,d⟩
  | true =>
    have e := center_flip clock (t-1-T)
    rw [show T+(t-1-T)=t-1 by omega,show t-1+1=t by omega] at e
    unfold Rule30Prize.center at e
    rw [w] at e
    have prev : cell (t-1) 0=false := by simpa using congrArg Bool.not e.symm
    have off : cell (t-1) 1=false := by
      apply Bool.eq_false_iff.mpr
      intro z
      have f := nextEast z
      rw [show t-1+1=t by omega,prev,a] at f
      contradiction
    apply no_AA (t-1) (fun i _ => phases clock (by omega) prev i)
    rw [show t-1+1=t by omega,show t-1+2=t+1 by omega,show t-1+3=t+2 by omega]
    exact ⟨off,a,b,c⟩

private theorem no0101 {T t : Nat} (clock : AltFrom T) (ht : T ≤ t) :
    ¬Four false true false true t := by
  rintro ⟨a,b,c,d⟩
  have e := center_flip clock (t-T)
  rw [show T+(t-T)=t by omega] at e
  unfold Rule30Prize.center at e
  have f := nextEast b
  rw [e,c] at f
  have w : cell t 0=false := by simpa using f.symm
  exact no_BB t (fun i _ => phases clock ht w i) ⟨a,b,c,d⟩

private theorem no1011 {T t : Nat} (clock : AltFrom T) (ht : T ≤ t) :
    ¬Four true false true true t := by
  rintro ⟨a,b,c,d⟩
  have e := center_flip clock (t-T)
  have f := center_flip clock (t+1-T)
  rw [show T+(t-T)=t by omega] at e
  rw [show T+(t+1-T)=t+1 by omega] at f
  unfold Rule30Prize.center at e f
  have g := nextEast c
  rw [f,e,← nextEast a,b,d] at g
  contradiction

private theorem inventory : ∀ x y z w : Bool, Nine x y z w ∨
    (x=true ∧ y=true ∧ z=false ∧ w=false) ∨
    (x=true ∧ y=true ∧ z=true) ∨ (y=true ∧ z=true ∧ w=true) ∨
    (x=false ∧ y=false ∧ z=false ∧ w=false) ∨
    (x=false ∧ y=true ∧ z=false ∧ w=true) ∨
    (x=true ∧ y=false ∧ z=true ∧ w=true) := by
  unfold Nine
  decide +kernel

theorem nine_or_ten {T : Nat} (clock : AltFrom T) (x y z w : Bool) :
    Again x y z w ↔ Nine x y z w ∨
      (x=true ∧ y=true ∧ z=false ∧ w=false ∧ Again true true false false) := by
  constructor
  · intro recurs
    obtain ⟨t,ht,h⟩ := recurs (T+1)
    rcases inventory x y z w with yes|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact Or.inl yes
    · exact Or.inr ⟨rfl,rfl,rfl,rfl,recurs⟩
    · exact False.elim (no111 clock t (by omega) ⟨h.1,h.2.1,h.2.2.1⟩)
    · exact False.elim (no111 clock (t+1) (by omega) h.2)
    · exact False.elim (no0000 clock ht h)
    · exact False.elim (no0101 clock (by omega) h)
    · exact False.elim (no1011 clock (by omega) h)
  · rintro (yes|⟨rfl,rfl,rfl,rfl,recur⟩)
    · intro a
      obtain ⟨b,_,hit⟩ := nine_deadline clock
      obtain ⟨t,lo,_,h⟩ := hit (a+b) (by omega) x y z w yes
      exact ⟨t,by omega,h⟩
    · exact recur


open Rule30Ether Rule30UniformEntry Rule30AlternatingArrivals

/-- The single optional four-letter word detects even gaps. -/
theorem four_even {T k n : Nat} (clock : AltFrom T)
    (on : gate trueRight T k=true) (next : NextKick trueRight T k n) :
    Four true true false false (T+2*k+1) ↔ n%2=0 := by
  have alt : Alt trueRight T := AltCenter.alt clock
  have law := law_of_alt trueRight_isR30 alt
  have off := law.lone k on
  have nt := law.toggle k off
  rw [net_of_return trueRight_isR30 alt next] at nt
  let t := T+2*k+1
  have e : T+2*(k+1)+1=t+2 := by unfold t; omega
  change cell t 1=true at on
  unfold gate at off
  rw [e] at off
  change cell (t+2) 1=false at off
  unfold net at nt
  rw [e] at nt
  change xor (cell (t+2) 1) (cell (t+2) 2) = _ at nt
  rw [off] at nt
  have w : cell (t+2) 0=false := e ▸ (clock (k+1)).2
  have c : cell t 0=false := (clock k).2
  have b := nextEast on
  rw [c] at b
  have z := step' (t+2) 1 0 1 2 rfl rfl rfl
  rw [w,off] at z
  change Four true true false false t ↔ _
  unfold Four
  have u : cell (t+2) 2= !(decide (n%2=0)) := by simpa using nt
  rw [on,b,off,z,u]
  simp [Rule30Jen.rule]

def EvenGaps (T : Nat) : Prop := ∀ a, ∃ k n, a ≤ k ∧ gate trueRight T k=true ∧
    (n=2 ∨ n=4) ∧ NextKick trueRight T k n

theorem tenth {T : Nat} (clock : AltFrom T) :
    Again true true false false ↔ EvenGaps T := by
  constructor
  · intro recur a
    obtain ⟨t,ht,h⟩ := recur (T+2*a+71)
    have c := nextEast h.1
    rw [h.2.1] at c
    let k := (t-T)/2
    have tk : t=T+2*k+1 := by
      by_cases e : t=T+2*k
      · rw [e,(clock k).1] at c
        contradiction
      unfold k at *
      omega
    have on : gate trueRight T k=true := by rw [tk] at h; exact h.1
    have alt : Alt trueRight T := AltCenter.alt clock
    obtain ⟨n,lo,hi,g⟩ := next_kick trueRight_isR30 alt (uniform_entry trueRight_isR30 alt (by omega)) on
    have ev := (four_even clock on g).mp (tk ▸ h)
    exact ⟨k,n,by omega,on,by omega,g⟩
  · intro many a
    obtain ⟨k,n,lo,on,ev,g⟩ := many a
    exact ⟨T+2*k+1,by omega,(four_even clock on g).mpr (by omega)⟩

end Ruliology.CellularAutomata.Rule30GapFive

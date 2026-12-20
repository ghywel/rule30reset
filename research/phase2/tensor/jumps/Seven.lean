module
public import GapFive

/-!
# All eastern triples but 111, conditional on centre alternation

The kit's TemporalPairsFlanks.pulse_window explains the 00110 around
either end of a gap. We use that same local mechanism below, with
Rule30PeriodTwo.no_AA and no_BB to fill in the intervening three cells.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GapFive
open Rule30Jen Rule30PeriodTwo Rule30PeriodTwoWidth13

private theorem phases {T : Nat} (clock : AltFrom T) {s : Nat}
    (hs : T ≤ s) (white : cell s 0=false) (j : Nat) :
    cell (s+j) 0=(j%2==1) := by
  induction j with
  | zero => exact white
  | succ j ih =>
    have e := center_flip clock (s+j-T)
    rw [show T+(s+j-T)=s+j by omega] at e
    unfold Rule30Prize.center at e
    change cell (s+j+1) 0=_
    rw [e,ih]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · rw [h,show (j+1)%2=1 by omega];rfl
    · rw [h,show (j+1)%2=0 by omega];rfl

private theorem nextEast {t : Nat} (h : cell t 1=true) :
    cell (t+1) 1 = !cell t 0 := by
  rw [step' t 1 0 1 2 rfl rfl rfl,h]
  cases cell t 0 <;> rfl

private theorem pulse {t : Nat} (alt : ∀ i, i < 4 → Rule30Prize.center (t+i)=(i%2==1))
    (h : cell (t+2) 1=true) :
    cell t 1=false ∧ cell (t+1) 1=false ∧ cell (t+3) 1=true ∧ cell (t+4) 1=false := by
  have c0 : cell t 0=false := alt 0 (by decide)
  have c1 : cell (t+1) 0=true := alt 1 (by decide)
  have c2 : cell (t+2) 0=false := alt 2 (by decide)
  have c3 : cell (t+3) 0=true := alt 3 (by decide)
  have y1 : cell (t+1) 1=false := by
    apply Bool.eq_false_iff.mpr
    intro x
    have g := nextEast x
    rw [c1,h] at g
    contradiction
  have y3 := nextEast h
  rw [c2] at y3
  have y4 := nextEast (show cell (t+3) 1=true from y3)
  rw [c3] at y4
  refine ⟨Bool.eq_false_iff.mpr (fun a => ?_),y1,y3,y4⟩
  have g := nextEast a
  rw [y1,c0] at g
  contradiction

private theorem forcePair {t : Nat} (alt : ∀ i, i < 4 → Rule30Prize.center (t+i)=(i%2==1))
    (a : cell t 1=false) (b : cell (t+2) 1=false) :
    cell (t+1) 1 = !cell (t+3) 1 := by
  have f := no_AA t alt
  have g := no_BB t alt
  cases x : cell (t+1) 1 <;> cases y : cell (t+3) 1
  · exact False.elim (f ⟨a,x,b,y⟩)
  · rfl
  · rfl
  · exact False.elim (g ⟨a,x,b,y⟩)

def marker : List Bool :=
  [true,false,false,true,true,false,true,false,false,false,true,false,false,true,true,false]

def Reads (t : Nat) : Prop := (List.range 16).map (fun j => cell (t+j) 1) = marker

theorem readMarker {T s : Nat} (clock : AltFrom T) (hs : T ≤ s)
    (g : Gap pulses (s+4)) : Reads (s+1) := by
  have on := g.1
  unfold pulses at on
  rw [kick_node,Rule30Prize.center,Bool.and_eq_true] at on
  have w4 : cell (s+4) 0=false := by simpa using on.1
  have w : cell s 0=false := by
    have e := center_flip clock (s-T)
    have e' := center_flip clock (s+1-T)
    have e'' := center_flip clock (s+2-T)
    have e''' := center_flip clock (s+3-T)
    rw [show T+(s-T)=s by omega] at e
    rw [show T+(s+1-T)=s+1 by omega] at e'
    rw [show T+(s+2-T)=s+2 by omega] at e''
    rw [show T+(s+3-T)=s+3 by omega] at e'''
    change Rule30Prize.center (s+4) = false at w4
    rw [e''',e'',e',e] at w4
    simpa [Rule30Prize.center] using w4
  have ev (n : Nat) (even : n%2=0) (i : Nat) (_hi : i<4) :
      Rule30Prize.center (s+n+i)=(i%2==1) := by
    rw [Nat.add_assoc,Rule30Prize.center,phases clock hs w,Nat.add_mod,even]
    simp
  have y4 : cell (s+4) 1=true := on.2
  have y14 : cell (s+14) 1=true := by
    have e := g.2.2
    unfold pulses at e
    rw [kick_node,Bool.and_eq_true] at e
    exact e.2
  have off (i : Nat) (lo : 0 < i) (hi : i < 10) (even : i % 2 = 0) :
      cell (s+4+i) 1=false := by
    have h := g.2.1 i lo hi
    unfold pulses at h
    rw [kick_node,Rule30Prize.center,phases clock (s:=s+4) (by omega) w4,even] at h
    simpa using h
  obtain ⟨y2,y3,y5,y6⟩ := pulse (ev 2 (by decide)) y4
  obtain ⟨y12,y13,y15,y16⟩ := pulse (ev 12 (by decide)) y14
  have y8 : cell (s+8) 1=false := off 4 (by decide) (by decide) (by decide)
  have y10 : cell (s+10) 1=false := off 6 (by decide) (by decide) (by decide)
  have y11 := forcePair (ev 10 (by decide)) y10 y12
  rw [y13] at y11
  have y9 := forcePair (ev 8 (by decide)) y8 y10
  rw [y11] at y9
  have y7 := forcePair (ev 6 (by decide)) y6 y8
  rw [y9] at y7
  have y1 : cell (s+1) 1=true := by
    cases z : cell s 1 with
    | false =>
      have e := forcePair (ev 0 (by decide)) z y2
      rw [y3] at e
      exact e
    | true => rw [nextEast z,w]; rfl
  unfold Reads
  change [cell (s+1) 1,cell (s+2) 1,cell (s+3) 1,cell (s+4) 1,
    cell (s+5) 1,cell (s+6) 1,cell (s+7) 1,cell (s+8) 1,
    cell (s+9) 1,cell (s+10) 1,cell (s+11) 1,cell (s+12) 1,
    cell (s+13) 1,cell (s+14) 1,cell (s+15) 1,cell (s+16) 1] = marker
  rw [y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15,y16]
  rfl

theorem marker_deadline {T : Nat} (clock : AltFrom T) :
    ∃ b, T ≤ b ∧ ∀ a, b ≤ a → ∃ r, a ≤ r ∧ r+15 < 2*a+111 ∧ Reads r := by
  obtain ⟨b,hb,hit⟩ := deadline clock
  refine ⟨b+1,by omega,fun a ha => ?_⟩
  obtain ⟨t,ht,up,g⟩ := hit (a+3) (by omega)
  have e : t-4+4=t := by omega
  refine ⟨t-4+1,by omega,by omega,readMarker (s:=t-4) clock (by omega) ?_⟩
  rw [e]
  exact g

def Triple (x y z : Bool) (t : Nat) : Prop :=
  cell t 1=x ∧ cell (t+1) 1=y ∧ cell (t+2) 1=z

theorem covers : ∀ x y z : Bool, ¬(x=true ∧ y=true ∧ z=true) →
    ∃ j : Fin 14, marker[j.val]?=some x ∧ marker[j.val+1]?=some y ∧ marker[j.val+2]?=some z := by
  decide +kernel

theorem triples_deadline {T : Nat} (clock : AltFrom T) :
    ∃ b, T ≤ b ∧ ∀ a, b ≤ a → ∀ x y z : Bool, ¬(x=true ∧ y=true ∧ z=true) →
      ∃ t, a ≤ t ∧ t+2 < 2*a+111 ∧ Triple x y z t := by
  obtain ⟨b,hb,hit⟩ := marker_deadline clock
  refine ⟨b,hb,fun a ha x y z neq => ?_⟩
  obtain ⟨r,lo,hi,read⟩ := hit a ha
  obtain ⟨j,e,f,g⟩ := covers x y z neq
  have get (i : Nat) (h : i < 16) : marker[i]?=some (cell (r+i) 1) := by
    unfold Reads at read
    rw [← read,List.getElem?_map,List.getElem?_range h]
    rfl
  rw [get _ (by omega)] at e f g
  refine ⟨r+j.val,by omega,by omega,Option.some.inj e, ?_, ?_⟩
  · rw [Nat.add_assoc]; exact Option.some.inj f
  · rw [Nat.add_assoc]; exact Option.some.inj g

theorem no111 {T : Nat} (clock : AltFrom T) (t : Nat) (ht : T ≤ t) :
    ¬Triple true true true t := by
  rintro ⟨a,b,c⟩
  have f := nextEast a
  have g := nextEast b
  have e := center_flip clock (t-T)
  rw [show T+(t-T)=t by omega] at e
  unfold Rule30Prize.center at e
  rw [e,← f,b] at g
  rw [c] at g
  contradiction

theorem seven {T : Nat} (clock : AltFrom T) (x y z : Bool) :
    (∀ a, ∃ t, a ≤ t ∧ Triple x y z t) ↔ ¬(x=true ∧ y=true ∧ z=true) := by
  constructor
  · rintro recur ⟨rfl,rfl,rfl⟩
    obtain ⟨t,ht,h⟩ := recur T
    exact no111 clock t ht h
  · intro neq a
    obtain ⟨b,_,hit⟩ := triples_deadline clock
    obtain ⟨t,lo,_,h⟩ := hit (a+b) (by omega) x y z neq
    exact ⟨t,by omega,h⟩

end Ruliology.CellularAutomata.Rule30GapFive

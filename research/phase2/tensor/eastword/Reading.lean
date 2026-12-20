module
public import Windows

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastWord
open Rule30Jen Rule30GapFive Rule30PeriodTwoWidth13

theorem phase {t : Nat} (hit : Reads t) : cell t 0 = true := by
  have y : tr t 1 16 = marker := hit
  have first : cell t 1 = true := List.cons.inj y |>.1
  have second : cell (t+1) 1 = false := List.cons.inj (List.cons.inj y).2 |>.1
  have e : cell (t+1) 1 = rule (cell t 0) (cell t 1) (cell t 2) := rfl
  rw [first, second] at e
  cases z : cell t 0
  · rw [z] at e
    contradiction
  · rfl

theorem gap_of_read {T t : Nat} (clock : AltFrom T) (ht : T ≤ t) (hit : Reads t) :
    ∃ i, t+3=T+2*i+1 ∧ Mark T i := by
  let k := (t-T)/2
  have et : t = T+2*k := by
    have b := phase hit
    have w := (clock k).2
    by_cases eq : t=T+2*k+1
    · rw [eq,w] at b
      contradiction
    · unfold k at *
      omega
  have p (j : Nat) : pulses (t+2*j) = false ∧ pulses (t+2*j+1) = cell (t+2*j+1) 1 := by
    rw [et,show T+2*k+2*j=T+2*(k+j) by omega]
    simp [pulses,kick_node,Rule30Prize.center,(clock _).1,(clock _).2]
  have r (j : Nat) (hj : j < 16) : some (cell (t+j) 1) = marker[j]? := by
    unfold Reads at hit
    rw [← hit,List.getElem?_map,List.getElem?_range hj]
    rfl
  refine ⟨k+1,by omega,?_⟩
  unfold Mark
  rw [show T+2*(k+1)+1=t+3 by omega]
  refine ⟨(p 1).2.trans (Option.some.inj (r 3 (by decide))),?_,
    (p 6).2.trans (Option.some.inj (r 13 (by decide)))⟩
  intro j lo hi
  have js : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (p 2).1
  · exact (p 2).2.trans (Option.some.inj (r 5 (by decide)))
  · exact (p 3).1
  · exact (p 3).2.trans (Option.some.inj (r 7 (by decide)))
  · exact (p 4).1
  · exact (p 4).2.trans (Option.some.inj (r 9 (by decide)))
  · exact (p 5).1
  · exact (p 5).2.trans (Option.some.inj (r 11 (by decide)))
  · exact (p 6).1

theorem equivalence {T t : Nat} (clock : AltFrom T) (ht : T < t) :
    Reads t ↔ ∃ i, t+3=T+2*i+1 ∧ Mark T i := by
  refine ⟨gap_of_read clock (by omega), ?_⟩
  rintro ⟨i,eq,m⟩
  have h := readMarker (s:=t-1) clock (by omega)
  rw [show t-1+1=t by omega,show t-1+4=T+2*i+1 by omega] at h
  exact h m

theorem recurrent {T : Nat} (clock : AltFrom T) (n : Nat) : ∃ i, n ≤ i ∧ Mark T i := by
  obtain ⟨b,hb,law⟩ := marker_deadline clock
  obtain ⟨t,lo,_,hit⟩ := law (b+2*n+1) (by omega)
  obtain ⟨i,e,m⟩ := gap_of_read clock (by omega) hit
  exact ⟨i,by omega,m⟩

end Ruliology.CellularAutomata.Rule30EastWord

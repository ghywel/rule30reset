import GapTransfer
import SeedFamilies
import Ruliology.CellularAutomata.Rule30UniformEntry

/-!
# A test for the actual singleton, using only four western prefixes

The reference, depth and four ages may all change with the requested cutoff.
No visibility, arrival colour or bound on the lag between witnesses is needed.
-/
namespace SplitForecast.SeedBudget
open Ruliology.CellularAutomata Rule30Jen Rule30Ether Rule30AlternatingArrivals
open Rule30UniformEntry
open GapBudget (Legal Next Admissible Matches Leaves)
open Recurrent (west Departure Prefix)

private theorem unique {F T k a b} (h : NextKick F T k a) (v : NextKick F T k b) : a=b := by
  by_cases l : a < b
  · exact False.elim (by have := v.2.2 a h.1 l; rw [h.2.1] at this; contradiction)
  by_cases r : b < a
  · exact False.elim (by have := h.2.2 b v.1 r; rw [v.2.1] at this; contradiction)
  omega

private theorem legal {T k : Nat} (h : AltCenter T) (age : 35 ≤ k) :
    Legal (fun i => gate trueRight T (k+i)) := by
  have step {j a : Nat} (v : Next (fun i => gate trueRight T (k+i)) j a) :
      NextKick trueRight T (k+j) a := by
    simpa only [Next,NextKick,Nat.add_assoc] using v
  apply GapBudget.legal_of_pairs
  · intro i quiet
    apply gate_words trueRight_isR30 h.alt [false,false,false,false,false]
      (by decide) (k+i-35)
    intro j hj
    change j < 5 at hj
    have zero : [false,false,false,false,false].getD j false = false := by
      match j with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _+5 => omega
    dsimp only
    rw [zero, show 35+(k+i-35+j) = k+(i+j) by omega]
    exact quiet _ hj
  · intro j a b pulse u v
    obtain ⟨p,q,p1,p2,pair⟩ := nine_pairs trueRight_isR30 h.alt (k:=k+j) (by omega) pulse
    obtain rfl := unique (step u) p1
    have w := step v
    rw [← Nat.add_assoc] at w
    obtain rfl := unique w p2
    simpa [gapPairs] using pair
  · intro j a pulse u
    obtain ⟨p,lb,_,nx⟩ := next_kick trueRight_isR30 h.alt
      (uniform_entry trueRight_isR30 h.alt (k:=k+j) (by omega)) pulse
    rwa [unique (step u) nx]

theorem late {T s : Nat} (h : AltCenter T) (age : T+70 ≤ s) :
    ∃ e, Admissible (shift cell s) e := by
  let e : Fin 2 := ⟨(s-T+1)%2, by omega⟩
  let k := (s-T)/2
  have phase : s+e.val = T+2*k+1 := by unfold e k; simp only; omega
  refine ⟨e,shift_rule SeedFamilies.physical s,?_,?_⟩
  · intro t
    unfold shift
    by_cases q : t%2 = e.val
    · rw [decide_eq_false (by omega : ¬t%2 ≠ e.val),
          show s+t=T+2*((s+t-T)/2)+1 by omega]
      exact (h _).2
    rw [decide_eq_true q, show s+t=T+2*((s+t-T)/2) by omega]
    exact (h _).1
  · have eq : GapBudget.gate (shift cell s) e = fun i => gate trueRight T (k+i) := by
      funext i
      unfold GapBudget.gate shift gate trueRight
      rw [show s+(2*i+e.val)=T+2*(k+i)+1 by omega]
      rfl
    rw [eq]
    exact legal h (by omega)

theorem leaves {T s d : Nat} {r : Row} (h : AltCenter T) (age : T+70 ≤ s)
    (p : Departure (west s) r d) : Leaves r d := by
  obtain ⟨e,a⟩ := late h age
  exact ⟨shift cell s,e,a,fun j hj => (p.1 j hj).symm,Ne.symm p.2⟩

/-- Four rows after the uniform entry deadline cannot have these four shapes. -/
theorem exclude {T s t u v d : Nat} {r : Row} (h : AltCenter T) (hd : 14 ≤ d)
    (hs : T+70 ≤ s) (ht : T+70 ≤ t) (hu : T+70 ≤ u) (hv : T+70 ≤ v)
    (p : Departure (west s) r d) (q : Departure (west t) r (d+2))
    (a : Departure (west u) r (d+4)) (b : Prefix (west v) r (d+5)) : False := by
  obtain ⟨e,f⟩ := late h hv
  have m : Matches r (shift cell v) (d+5) := fun j hj => (b j hj).symm
  exact GapBudget.no_three_departures f hd m (leaves h hs p) (leaves h ht q) (leaves h hu a)

/-- Unboundedly late batches suffice. The four ages need not be simultaneous. -/
theorem no_alternation
    (many : ∀ A, ∃ r d, 14 ≤ d ∧ ∃ s ≥ A, ∃ t ≥ A, ∃ u ≥ A, ∃ v ≥ A,
      Departure (west s) r d ∧ Departure (west t) r (d+2) ∧
      Departure (west u) r (d+4) ∧ Prefix (west v) r (d+5)) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T,h⟩
  obtain ⟨_,_,hd,_,hs,_,ht,_,hu,_,hv,p,q,a,b⟩ := many (T+70)
  exact exclude h hd hs ht hu hv p q a b

end SplitForecast.SeedBudget

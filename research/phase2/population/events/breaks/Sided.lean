module
public import Parity
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-! Predicting the interrupting side from lives. All dates name outgoing events. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

variable {x : History} {s L : Nat} {j : Int}

/-- When E is white at the death preceding a singleton, exactly one of
the two consecutive birth dates interrupts E. Other dates are unrestricted. -/
theorem either_birth (law : Law x) (w : x s j = false) (b : x (s+1) j = true)
    (d : x (s+2) j = false) (e : x s (j+1) = false) :
    emptyAt x s (j+1) = !emptyAt x (s+2) (j+1) := by
  have test : ∀ a g h : Bool,
      let v := rule false false a
      let f := rule false a g
      let u := rule true v f
      let z := rule v f h
      (!v) = (u || rule false u z) := by decide
  have t := test (x s (j+2)) (x s (j+3)) (x (s+1) (j+3))
  unfold Law at law
  simp only [emptyAt, Bool.not_not]
  rw [law (s+2) (j+1), law (s+1) (j+1), law (s+1) (j+1+1),law s (j+1),law s (j+1+1)]
  simp only [Int.add_sub_cancel,w,b,d,e,show j+1+1=j+2 by omega,
    show j+2-1=j+1 by omega,show j+2+1=j+3 by omega,Bool.false_or]
  rw [law s (j+1),Int.add_sub_cancel,show j+1+1=j+2 by omega,e,w]
  exact t

/-- If the previous lifetime is odd and E has not been interrupted
through that death, the following singleton gives two exclusive dates. -/
theorem odd_single (law : Law x) (w : x s j = false)
    (life : ∀ k, k<L → x (s+k+1) j = true)
    (d : x (s+L+1) j = false) (b : x (s+L+1+1) j = true) (d' : x (s+L+1+2) j = false)
    (odd : (L + emptyCount x s (j+1) (L+1))%2 = 1) :
    emptyAt x (s+L+1) (j+1) = !emptyAt x (s+L+1+2) (j+1) := by
  apply either_birth law d b d'
  apply Bool.eq_false_iff.mpr
  intro h; have := (east_parity law w life).mp h
  omega

/-- An alternating centre beginning on white leaves W active and
requires an E interruption among the first five transitions. -/
theorem alternating (law : Law x)
    (drive : ∀ k, k ≤ 6 → x (s+k) j = decide (k%2 = 1)) :
    (∀ i, i<5 → emptyAt x (s+i) (j-1) = false) ∧
    ∃ i, i<5 ∧ emptyAt x (s+i) (j+1) = true := by
  have w : x s j = false := drive 0 (by decide)
  have a : x (s+1) j = true := drive 1 (by decide)
  have b : x (s+2) j = false := drive 2 (by decide)
  have c : x (s+3) j = true := drive 3 (by decide)
  have d : x (s+4) j = false := drive 4 (by decide)
  have e : x (s+5) j = true := drive 5 (by decide)
  have f : x (s+6) j = false := drive 6 (by decide)
  constructor
  · intro i h
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with r|r|r|r|r <;> subst i
    · rw [Nat.add_zero,west_birth law w a,b,Bool.false_and]
    · rw [west_life law a,b,Bool.false_and]
    · rw [west_birth law b c,d,Bool.false_and]
    · rw [west_life law c,d,Bool.false_and]
    · rw [west_birth law d e,f,Bool.false_and]
  by_cases h : emptyAt x s (j+1) = true
  · exact ⟨0,by decide,h⟩
  by_cases g : emptyAt x (s+1) (j+1) = true
  · exact ⟨1,by decide,g⟩
  have p := odd_single (L:=1) law w (fun k hk => by rw [show k=0 by omega]; exact a)
    b c d (by simp [emptyCount,Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr g])
  by_cases k : emptyAt x (s+4) (j+1) = true
  · exact ⟨4,by decide,k⟩
  exact ⟨2,by decide,p.trans (by rw [show s+1+1+2=s+4 by omega,Bool.eq_false_iff.mpr k];rfl)⟩

/-- Nine black ticks force the pair 01 on the right, by the kit.
Ten therefore force a particular empty event at the eastern site. -/
theorem ten_east (r : Int → Bool)
    (black : ∀ k, k < 10 → evol r (s+k) j = true) :
    emptyAt (evol r) (s+9) (j+1) = true := by
  have h := Rule30FiniteBlackRuns.nine_black r s j (fun k hk => black k (by omega))
  rw [emptyAt,law_evol r (s+9) (j+1), Int.add_sub_cancel, show j+1+1=j+2 by omega,
    h.1,h.2,black 9 (by decide)]
  rfl

/-- At twelve black ticks both neighbours are certainly empty on the
same transition, while the selected cell survives. -/
theorem twelve_both (r : Int → Bool)
    (black : ∀ k, k < 12 → evol r (s+k) j = true) :
    emptyAt (evol r) (s+9) (j-1) = true ∧ emptyAt (evol r) (s+9) (j+1) = true := by
  refine ⟨?_,ten_east r (fun k hk => black k (by omega))⟩
  rw [west_life (law_evol r) (black 9 (by decide)), black 10 (by decide),black 11 (by decide)]
  rfl

end Ruliology.CellularAutomata.Rule30EventWords

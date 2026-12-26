import Ruliology.CellularAutomata.Rule30SettledRepeats
import Ruliology.CellularAutomata.Rule30PairedColumnRuns
import Ruliology.CellularAutomata.Rule30FiniteConfigs
/-! The two run ceilings of E3 out of lemmas already in the kit. -/
open Ruliology.CellularAutomata
open Rule30Realization (evol)

/-- The nearest black cell west of a white one, given a black cell `d` places away. -/
theorem last_black (f : Int → Bool) (a : Int) (d : Nat) (h : f (a - d) = true) (ha : f a = false) :
    ∃ g : Int, a - d ≤ g ∧ g < a ∧ f g = true ∧ ∀ k, g < k → k ≤ a → f k = false := by
  induction d with
  | zero => simp_all
  | succ d ih =>
    by_cases z : ∃ e : Nat, e ≤ d ∧ f (a - e) = true
    · clear ih
      obtain ⟨e, he, hf⟩ := z
      induction e using Nat.strongRecOn with
      | ind e ih =>
        by_cases y : ∃ e' < e, f (a - e') = true
        · obtain ⟨e', l, hf'⟩ := y; exact ih e' l (by omega) hf'
        · refine ⟨a - e, by omega, ?_, hf, fun k h1 h2 => ?_⟩
          · by_cases e0 : e = 0
            · subst e0; simp_all
            · omega
          · by_cases q : f k = true
            · exact absurd ⟨(a - k).toNat, by omega, by rw [show a - ((a-k).toNat : Int) = k by omega]; exact q⟩ y
            · simpa using q
    · refine ⟨a - (d+1 : Nat), by omega, by omega, h, fun k h1 h2 => ?_⟩
      by_cases q : f k = true
      · exact absurd ⟨(a - k).toNat, by omega, by rw [show a - ((a-k).toNat : Int) = k by omega]; exact q⟩ z
      · simpa using q

/-- Inside a settled band of a row with a leftmost black cell, white runs have length at most `2P - 1`. E3's
`western_strip_no_white_run` allows `2P`, and asks for the period at every tick rather than at two. -/
theorem strip_from_kit (c : Int → Bool) (edge : c 0 = true) (west : ∀ j < 0, c j = false)
    (P K t : Nat) (hP : 1 ≤ P) (htP : P ≤ t)
    (hper : ∀ j : Nat, j < K → evol c t ((j:Int) - t) = evol c (t-P) ((j:Int) - (t-P : Nat)))
    (a : Int) (haL : -(t:Int) ≤ a) (haR : a + (2*P : Int) + t ≤ K) :
    ∃ j < 2*P, evol c t (a+j) = true := by
  refine Classical.byContradiction fun no => ?_
  have white : ∀ j : Nat, j < 2*P → evol c t (a+j) = false := fun j hj => by
    cases h : evol c t (a+j) with
    | false => rfl
    | true => exact absurd ⟨j, hj, h⟩ no
  have left (s : Nat) : evol c s (-(s:Int)) = true := by
    simpa using Rule30FiniteConfigs.evol_left_edge (lo := 0) edge west s
  have out (s : Nat) (q : Int) (h : q < -(s:Int)) : evol c s q = false :=
    Rule30FiniteConfigs.evol_eq_false_of_lt (lo := 0) west s q (by omega)
  obtain ⟨g, g1, g2, g3, g4⟩ := last_black (evol c t) a (a + t).toNat
    (by rw [show a - ((a+t).toNat : Int) = -t by omega]; exact left t) (by simpa using white 0 (by omega))
  have := Rule30SettledRepeats.lemma_B3_sharp c 0 t P (g+t) (a+2*P-1+t) (a+2*P-1+t) hP htP (by omega)
    (Int.le_refl _) (fun k hk => by
      unfold Rule30ClockNearSquares.D
      by_cases kn : k < 0
      · rw [out _ _ (by omega), out _ _ (by omega)]
      · have := hper k.toNat (by omega)
        rw [show (k.toNat : Int) = k by omega] at this
        rw [show (0:Int) - (t:Int) + k = k - t by omega, this]
        congr 1; omega)
    (by unfold Rule30ClockNearSquares.D; rw [show (0:Int) - t + (g+t) = g by omega]; exact g3)
    (fun k h1 h2 => by
      unfold Rule30ClockNearSquares.D
      by_cases q : (0:Int) - t + k ≤ a
      · exact g4 _ (by omega) q
      · have := white (0 - t + k - a).toNat (by omega)
        rwa [show a + ((0 - (t:Int) + k - a).toNat : Int) = 0 - t + k by omega] at this)
  omega
/-- E3's `periodic_no_white_run` from the kit's `zero_run_le`, with two periodic columns in place of all. -/
theorem periodic_from_kit (x : Int → Bool) (P : Nat) (hP : 2 ≤ P) (c : Int)
    (h0 : ∀ t, evol x t c = evol x (t+P) c) (h1 : ∀ t, evol x t (c+1) = evol x (t+P) (c+1))
    (hnz : ∃ t, evol x t c = true) (i : Int) (hi : i + (2*P : Int) - 1 ≤ c) :
    ∃ j < 2*P-1, x (i+j) = true := by
  refine Classical.byContradiction fun no => ?_
  have tr (t : Nat) (p : Int) : evol (fun q => x (q+c)) t p = evol x t (p+c) := by
    induction t generalizing p with
    | zero => rfl
    | succ t ih =>
      change Rule30Jen.rule _ _ _ = Rule30Jen.rule _ _ _
      rw [ih, ih, ih, show p-1+c = p+c-1 by omega, show p+1+c = p+c+1 by omega]
  have := Rule30PairedColumnRuns.zero_run_le (fun q => x (q+c)) P hP
    (fun t => by rw [tr, tr]; simpa using h0 t)
    (fun t => by rw [tr, tr, Int.add_comm 1 c]; exact h1 t)
    (by obtain ⟨t, h⟩ := hnz; exact ⟨t, by rw [tr]; simpa using h⟩)
    (c - i - (2*P-2 : Nat)).toNat (2*P-1) (by omega) (fun k k1 k2 => by
      cases h : x (-(k:Int)+c) with
      | false => rfl
      | true => exact absurd ⟨(-(k:Int)+c-i).toNat, by omega, by
          rw [show i + ((-(k:Int)+c-i).toNat : Int) = -(k:Int)+c by omega]; exact h⟩ no)
  omega
#print axioms strip_from_kit
#print axioms periodic_from_kit

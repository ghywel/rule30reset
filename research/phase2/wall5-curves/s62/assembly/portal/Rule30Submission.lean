import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Problem3
import Ruliology.CellularAutomata.Rule30RightPeriods
import Ruliology.CellularAutomata.Rule30Problem3Bounds
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30WhiteSpacing
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30FrontLaw

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### Carried from the kit, newer than the verifier's commit: the factorial, from Rule30SuperluminalWaves -/

namespace Rule30SuperluminalWaves

/-- `n!`, written out to stay in core Lean. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact : ∀ {p n : Nat}, 0 < p → p ≤ n → p ∣ fact n
  | _, 0, hp, h => absurd h (by omega)
  | p, n + 1, hp, h => by
    by_cases hpn : p = n + 1
    · subst hpn
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact hp (by omega)) (Nat.dvd_mul_left _ _)

end Rule30SuperluminalWaves

/-! ### Carried from the kit, newer than the verifier's commit: radix automata, finite kernels and their characterization, from Rule30UniversalRadixAutomaticity -/

namespace Rule30UniversalRadixAutomaticity
open Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3

structure RadixAutomaton (b : Nat) where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) -> Fin b -> Fin (q + 1)
  out : Fin (q + 1) -> Bool

def RadixAutomaton.evalAux {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) :
    Nat -> Fin (A.q + 1) -> Nat -> Bool
  | 0, st, _ => A.out st
  | _ + 1, st, 0 => A.out st
  | fuel + 1, st, x + 1 =>
    A.evalAux hb fuel (A.step st ⟨(x + 1) % b, Nat.mod_lt (x + 1) (by omega)⟩) ((x + 1) / b)

def RadixAutomaton.evalFrom {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) (n : Nat) : Bool :=
  A.evalAux hb n st n

def RadixAutomaton.eval {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) (n : Nat) : Bool :=
  A.evalFrom hb A.init n

def IsRadixAutomatic (b : Nat) (hb : 2 ≤ b) (f : Nat -> Bool) : Prop :=
  exists A : RadixAutomaton b, forall n : Nat, A.eval hb n = f n

private theorem evalAux_eq_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b) :
    forall (f1 f2 : Nat) (st : Fin (A.q + 1)) (x : Nat), x ≤ f1 -> x ≤ f2 ->
      A.evalAux hb f1 st x = A.evalAux hb f2 st x
  | 0, f2, st, x, h1, _ => by
    have hx0 : x = 0 := by omega
    subst hx0; cases f2 <;> rfl
  | _ + 1, 0, st, x, _, h2 => by
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | _ + 1, _ + 1, _, 0, _, _ => rfl
  | f1 + 1, f2 + 1, st, x + 1, h1, h2 => by
    dsimp only [RadixAutomaton.evalAux]
    have hdiv : (x + 1) / b ≤ x := by have := Nat.div_lt_self (show 0 < x + 1 by omega) (by omega : 1 < b); omega
    exact evalAux_eq_ur hb A f1 f2 _ ((x + 1) / b) (by omega) (by omega)

private theorem evalFrom_pos_ur {b : Nat} (hb : 2 ≤ b) (A : RadixAutomaton b)
    (st : Fin (A.q + 1)) {x : Nat} (hx : 1 ≤ x) :
    A.evalFrom hb st x = A.evalFrom hb (A.step st ⟨x % b, Nat.mod_lt x (by omega)⟩) (x / b) := by
  rcases x with _ | m
  · omega
  · unfold RadixAutomaton.evalFrom
    have hdiv : (m + 1) / b ≤ m := by have := Nat.div_lt_self (show 0 < m + 1 by omega) (by omega : 1 < b); omega
    change A.evalAux hb m (A.step st ⟨(m + 1) % b, _⟩) ((m + 1) / b) = _
    exact evalAux_eq_ur hb A m ((m + 1) / b) _ ((m + 1) / b) hdiv (Nat.le_refl _)

def HasFiniteRadixKernel (b : Nat) (_hb : 2 ≤ b) (f : Nat -> Bool) : Prop :=
  exists (m : Nat) (init : Fin (m + 1)) (G : Fin (m + 1) -> (Nat -> Bool))
    (tr : Fin (m + 1) -> Fin b -> Fin (m + 1)),
    (forall n : Nat, G init n = f n) ∧
    (forall (s : Fin (m + 1)) (d : Fin b) (n : Nat), G s (b * n + d.val) = G (tr s d) n)

def FiniteListCoversRadixSlices (b : Nat) (f : Nat -> Bool) : Prop :=
  exists S : List (Nat -> Bool),
    forall (k r : Nat), r < b ^ k -> exists g : Nat -> Bool, g ∈ S ∧ forall n : Nat, f (b ^ k * n + r) = g n

/-- Universal base-`b` Cobham-Eilenberg kernel equivalence: for every radix `b >= 2` and every
`f : Nat -> Bool`, LSB base-`b` automaticity, coalgebraic finite base-`b` kernel closure, and
finite list coverage of all base-`b` slices `n |-> f (b^k * n + r)` (`r < b^k`) are equivalent
(`finite_radix_kernel_characterization_for_all_bases`). -/
theorem finite_radix_kernel_characterization_for_all_bases
    (b : Nat) (hb : 2 ≤ b) (f : Nat -> Bool) :
    (IsRadixAutomatic b hb f ↔ HasFiniteRadixKernel b hb f) ∧
    (HasFiniteRadixKernel b hb f ↔ FiniteListCoversRadixSlices b f) := by
  have h12 : IsRadixAutomatic b hb f -> HasFiniteRadixKernel b hb f := by
    rintro ⟨A, hA⟩
    let Q := A.q + 1
    let encP (st : Fin Q) (v0 : Bool) : Fin (2 * Q) :=
      ⟨2 * st.val + (if v0 then 1 else 0), by cases v0 <;> simp <;> omega⟩
    let toFin (p : Fin (2 * Q)) : Fin ((2 * A.q + 1) + 1) := ⟨p.val, by dsimp only [Q] at p; omega⟩
    let stOf (p : Fin ((2 * A.q + 1) + 1)) : Fin Q := ⟨p.val / 2, by dsimp only [Q]; omega⟩
    let v0Of (p : Fin ((2 * A.q + 1) + 1)) : Bool := decide (p.val % 2 = 1)
    let G (p : Fin ((2 * A.q + 1) + 1)) (n : Nat) : Bool :=
      if n = 0 then v0Of p else A.evalFrom hb (stOf p) n
    let tr (p : Fin ((2 * A.q + 1) + 1)) (d : Fin b) : Fin ((2 * A.q + 1) + 1) :=
      let st' := A.step (stOf p) d
      let v0' := if d.val = 0 then v0Of p else A.out st'
      toFin (encP st' v0')
    have hst_enc : forall (st : Fin Q) (v : Bool), stOf (toFin (encP st v)) = st := by
      intro st v; apply Fin.ext; dsimp only [stOf, toFin, encP]; cases v <;> simp <;> omega
    have hv0_enc : forall (st : Fin Q) (v : Bool), v0Of (toFin (encP st v)) = v := by
      intro st v; dsimp only [v0Of, toFin, encP]; cases v <;> simp <;> omega
    refine ⟨2 * A.q + 1, toFin (encP A.init (A.out A.init)), G, tr, fun n => ?_, fun p d n => ?_⟩
    · dsimp only [G]; rw [hst_enc, hv0_enc]
      by_cases hn0 : n = 0
      · subst hn0; rw [ite_eq_left rfl, ← hA 0]; rfl
      · rw [ite_eq_right hn0, ← hA n]; rfl
    · dsimp only [G, tr]; rw [hst_enc, hv0_enc]
      by_cases hn0 : n = 0
      · subst hn0; rw [Nat.mul_zero, Nat.zero_add]
        by_cases hd0 : d.val = 0
        · simp [hd0]
        · rw [ite_eq_right hd0, ite_eq_left rfl, ite_eq_right hd0]
          have hd_pos : 1 ≤ d.val := by omega
          rw [evalFrom_pos_ur hb A (stOf p) hd_pos]
          have hmod_d : (⟨d.val % b, Nat.mod_lt d.val (by omega)⟩ : Fin b) = d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
          rw [hmod_d, Nat.div_eq_of_lt d.isLt]; rfl
      · have hbn1 : 1 ≤ b * n + d.val := by
          have := Nat.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ n by omega); omega
        have hbn_pos : b * n + d.val ≠ 0 := by omega
        rw [ite_eq_right hbn_pos, ite_eq_right hn0]
        rw [evalFrom_pos_ur hb A (stOf p) hbn1]
        have hmod : (b * n + d.val) % b = d.val := by
          rw [Nat.add_comm, Nat.mul_comm b n, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
        have hdiv : (b * n + d.val) / b = n := by
          rw [Nat.add_comm, Nat.mul_comm b n, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.isLt, Nat.zero_add]
        have hfin : (⟨(b * n + d.val) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) = d := Fin.ext hmod
        rw [hfin, hdiv]
  have h21 : HasFiniteRadixKernel b hb f -> IsRadixAutomatic b hb f := by
    rintro ⟨m, init, G, tr, hinit, htr⟩
    let A : RadixAutomaton b := { q := m, init := init, step := tr, out := fun s => G s 0 }
    have hev : forall (n : Nat) (s : Fin (m + 1)), A.evalFrom hb s n = G s n := by
      intro n; induction n using Nat.strongRecOn with
      | ind y ih =>
        intro s
        rcases y with _ | ym
        · rfl
        · rw [evalFrom_pos_ur hb A s (Nat.succ_pos ym)]
          have hih := ih ((ym + 1) / b) (Nat.div_lt_self (Nat.succ_pos ym) (by omega)) (tr s ⟨(ym + 1) % b, Nat.mod_lt _ (by omega)⟩)
          rw [hih, ← htr s ⟨(ym + 1) % b, Nat.mod_lt _ (by omega)⟩ ((ym + 1) / b)]
          congr 1; dsimp only; exact Nat.div_add_mod (ym + 1) b
    exact ⟨A, fun n => (hev n init).trans (hinit n)⟩
  have h23 : HasFiniteRadixKernel b hb f -> FiniteListCoversRadixSlices b f := by
    rintro ⟨m, init, G, tr, hinit, htr⟩
    let S : List (Nat -> Bool) := (List.range (m + 1)).map (fun i => G ⟨i % (m + 1), Nat.mod_lt i (Nat.succ_pos m)⟩)
    have hslice : forall (k r : Nat), r < b ^ k -> exists s : Fin (m + 1), forall n : Nat, f (b ^ k * n + r) = G s n := by
      intro k; induction k with
      | zero =>
        intro r hr; have hr0 : r = 0 := by simp at hr; omega
        subst hr0; refine ⟨init, fun n => ?_⟩; simp [hinit n]
      | succ k' ih =>
        intro r hr
        have hbk_pos : 0 < b ^ k' := Nat.pow_pos (by omega)
        have hq_lt : r / (b ^ k') < b := by
          refine Classical.byContradiction fun hge => ?_
          have hmul : b * (b ^ k') ≤ (r / (b ^ k')) * (b ^ k') := Nat.mul_le_mul_right (b ^ k') (by omega)
          have hdiv := Nat.div_mul_le_self r (b ^ k')
          rw [Nat.pow_succ, Nat.mul_comm (b ^ k') b] at hr; omega
        obtain ⟨s0, hs0⟩ := ih (r % (b ^ k')) (Nat.mod_lt r hbk_pos)
        let d : Fin b := ⟨r / (b ^ k'), hq_lt⟩
        refine ⟨tr s0 d, fun n => ?_⟩
        rw [← htr s0 d n]
        have hidx : b ^ (k' + 1) * n + r = b ^ k' * (b * n + d.val) + r % (b ^ k') := by
          have hdm := Nat.div_add_mod r (b ^ k')
          dsimp only [d]; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add]; omega
        rw [hidx]; exact hs0 (b * n + d.val)
    refine ⟨S, fun k r hr => ?_⟩
    obtain ⟨s, hs⟩ := hslice k r hr
    refine ⟨G s, ?_, hs⟩
    have hmem : s.val ∈ List.range (m + 1) := List.mem_range.2 s.isLt
    have hfin : (⟨s.val % (m + 1), Nat.mod_lt s.val (Nat.succ_pos m)⟩ : Fin (m + 1)) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    exact List.mem_map.2 ⟨s.val, hmem, congrArg G hfin⟩
  have h32 : FiniteListCoversRadixSlices b f -> HasFiniteRadixKernel b hb f := by
    rintro ⟨S, hcov⟩
    let L : List (Nat -> Bool) := f :: S
    let isSl (g : Nat -> Bool) : Prop := exists k r : Nat, r < b ^ k ∧ forall n : Nat, g n = f (b ^ k * n + r)
    have hf_sl : isSl f := ⟨0, 0, by rw [Nat.pow_zero]; decide, fun n => by rw [Nat.pow_zero, Nat.one_mul]; rfl⟩
    let getL (i : Fin (S.length + 1)) : Nat -> Bool := L[i.val]'(by dsimp only [L]; exact i.isLt)
    let G (i : Fin (S.length + 1)) : Nat -> Bool :=
      open Classical in if isSl (getL i) then getL i else f
    have hG_sl : forall i : Fin (S.length + 1), isSl (G i) := by
      intro i; dsimp only [G]
      by_cases hsl : isSl (getL i)
      · rw [ite_eq_left hsl]; exact hsl
      · rw [ite_eq_right hsl]; exact hf_sl
    have hstep_ex : forall (i : Fin (S.length + 1)) (d : Fin b),
        exists j : Fin (S.length + 1), forall n : Nat, G i (b * n + d.val) = G j n := by
      intro i d
      obtain ⟨k, r, hr_lt, hGi⟩ := hG_sl i
      have hr'_lt : b ^ k * d.val + r < b ^ (k + 1) := by
        have h1 : b ^ k * d.val + r < b ^ k * d.val + b ^ k := Nat.add_lt_add_left hr_lt _
        rw [← Nat.mul_succ] at h1
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left (b ^ k) d.isLt)
      obtain ⟨g, hgS, hg_eq⟩ := hcov (k + 1) (b ^ k * d.val + r) hr'_lt
      have hgL : g ∈ L := List.mem_cons_of_mem f hgS
      obtain ⟨idx, hidx_lt, hget_eq⟩ := List.getElem_of_mem hgL
      let j : Fin (S.length + 1) := ⟨idx, by dsimp only [L] at hidx_lt; simpa using hidx_lt⟩
      have hgetj : getL j = g := hget_eq
      have hj_sl : isSl (getL j) := ⟨k + 1, b ^ k * d.val + r, hr'_lt, fun n => by rw [hgetj]; exact (hg_eq n).symm⟩
      have hGj : G j = g := by dsimp only [G]; rw [ite_eq_left hj_sl, hgetj]
      refine ⟨j, fun n => ?_⟩
      rw [hGj, hGi (b * n + d.val), ← hg_eq n]
      congr 1; rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    let tr (i : Fin (S.length + 1)) (d : Fin b) : Fin (S.length + 1) :=
      Classical.choose (hstep_ex i d)
    refine ⟨S.length, ⟨0, Nat.succ_pos _⟩, G, tr, fun n => ?_, fun i d n => Classical.choose_spec (hstep_ex i d) n⟩
    have h0 : getL ⟨0, Nat.succ_pos _⟩ = f := rfl
    dsimp only [G]; rw [h0, ite_eq_left hf_sl]
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

end Rule30UniversalRadixAutomaticity

/-! ### Carried from the kit, newer than the verifier's commit: crossing sequences, splicing and fooling sets (G.P.J.W. Quint), from Rule30CrossingSequences -/

namespace Rule30CrossingSequences
open Ruliology.CellularAutomata.Rule30Prize Ruliology.CellularAutomata.Rule30Problem3

def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private theorem filter_neq_length_lt {α : Type} [DecidableEq α] :
    forall (xs : List α) (a : α), a ∈ xs ->
      (xs.filter (fun z => !(decide (z = a)))).length + 1 ≤ xs.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter, decide_true, Bool.not_true]
      have hle : (xs.filter (fun z => !decide (z = x))).length ≤ xs.length := List.length_filter_le _ _
      dsimp only [List.length]; omega
    · simp only [List.filter, decide_eq_false hxa, Bool.not_false]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · have ih := filter_neq_length_lt xs a hmem
        dsimp only [List.length] at ih ⊢; omega

private theorem noDup_subset_length_le {α : Type} [DecidableEq α] :
    forall (us vs : List α), NoDup us -> (forall u, u ∈ us -> u ∈ vs) -> us.length ≤ vs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: us, vs, ⟨hna, hnd⟩, hsub => by
    have ha : a ∈ vs := hsub a List.mem_cons_self
    have hsub' : forall u, u ∈ us -> u ∈ vs.filter (fun z => !decide (z = a)) := by
      intro u hu
      have huv : u ∈ vs := hsub u (List.mem_cons_of_mem a hu)
      have hne : u ≠ a := fun heq => hna (heq ▸ hu)
      exact List.mem_filter.mpr ⟨huv, by simp [hne]⟩
    have ih := noDup_subset_length_le us (vs.filter (fun z => !decide (z = a))) hnd hsub'
    have hlt := filter_neq_length_lt vs a ha
    dsimp only [List.length]; omega

private theorem noDup_map_of_inj_on {α β : Type} (f : α -> β) :
    forall {xs : List α}, NoDup xs ->
      (forall x y, x ∈ xs -> y ∈ xs -> f x = f y -> x = y) -> NoDup (xs.map f)
  | [], _, _ => trivial
  | x :: xs, ⟨hnx, hnd⟩, hinj => by
    refine ⟨?_, noDup_map_of_inj_on f hnd (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx : y = x := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hfy
    exact hnx (hyx ▸ hy)

private theorem sumNat_add_map {α : Type} (f g : α -> Nat) :
    forall xs : List α, sumNat (xs.map f) + sumNat (xs.map g) = sumNat (xs.map (fun x => f x + g x))
  | [] => rfl
  | x :: xs => by simp only [List.map, sumNat, ← sumNat_add_map f g xs]; omega

private theorem sumNat_const {α : Type} (c : Nat) :
    forall xs : List α, sumNat (xs.map (fun _ => c)) = c * xs.length
  | [] => by simp [sumNat]
  | _ :: xs => by simp only [List.map, List.length, sumNat, sumNat_const c xs, Nat.mul_succ]; omega

theorem noDup_filter {α : Type} (q : α → Bool) : ∀ {l : List α}, NoDup l → NoDup (l.filter q)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.filter_cons]
    split
    · exact ⟨fun h => hx (List.mem_filter.1 h).1, noDup_filter q hxs⟩
    · exact noDup_filter q hxs

/-- Over a list, the entries above `L` contribute at least `L + 1` each. -/
theorem succ_mul_long_le_sumNat {α : Type} (g : α → Nat) (L : Nat) : ∀ l : List α,
    (L + 1) * (l.length - (l.filter fun p => decide (g p ≤ L)).length) ≤ sumNat (l.map g)
  | [] => by simp [sumNat]
  | x :: xs => by
    have ih := succ_mul_long_le_sumNat g L xs
    have hle := List.length_filter_le (fun p => decide (g p ≤ L)) xs
    simp only [List.filter_cons, List.map_cons, sumNat, List.length_cons]
    by_cases hx : g x ≤ L
    · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons]
      rw [show xs.length + 1 - ((xs.filter fun p => decide (g p ≤ L)).length + 1) =
        xs.length - (xs.filter fun p => decide (g p ≤ L)).length by omega]; omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      rw [show xs.length + 1 - (xs.filter fun p => decide (g p ≤ L)).length =
        (xs.length - (xs.filter fun p => decide (g p ≤ L)).length) + 1 by omega, Nat.mul_add,
        Nat.mul_one]; omega

def runCfg {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c =>
    match c.step with
    | .inl out => .inl out
    | .inr c' => runCfg t c'

def runSteps {M : Machine} : Nat -> Cfg M -> Option (Cfg M)
  | 0, c => some c
  | k + 1, c =>
    match c.step with
    | .inl _ => none
    | .inr c' => runSteps k c'

def exactSteps {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c =>
    match c.step with
    | .inl _ => 1
    | .inr c' => 1 + exactSteps t c'

def stepCrosses (b : Int) (h1 h2 : Int) : Bool :=
  decide ((h1 ≤ b ∧ b < h2) ∨ (b < h1 ∧ h2 ≤ b))

def crossingSeq {M : Machine} (b : Int) : Nat -> Cfg M -> List (Fin (M.q + 1))
  | 0, _ => []
  | t + 1, c =>
    match c.step with
    | .inl _ => []
    | .inr c' =>
      if stepCrosses b c.head c'.head then c'.state :: crossingSeq b t c'
      else crossingSeq b t c'

def lastActiveWest {M : Machine} (b : Int) : Nat -> Cfg M -> Bool
  | 0, c => decide (c.head ≤ b)
  | t + 1, c =>
    match c.step with
    | .inl _ => decide (c.head ≤ b)
    | .inr c' => lastActiveWest b t c'

private theorem runCfg_step_snoc {M : Machine} : forall (t : Nat) (c : Cfg M),
  runCfg (t + 1) c = (match runCfg t c with | .inl b => .inl b | .inr c' => runCfg 1 c')
  | 0, _ => rfl
  | t + 1, c => by
    dsimp only [runCfg]
    cases c.step with
    | inl b => rfl
    | inr c' => exact runCfg_step_snoc t c'

theorem run_eq_runCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by
    rw [Machine.run, run_eq_runCfg M n t, runCfg_step_snoc t (M.init n)]
    cases hrc : runCfg t (M.init n) with
    | inl b => rfl
    | inr c' => dsimp only [runCfg]; cases c'.step <;> rfl

private theorem halted_pos {M : Machine} {t : Nat} {c : Cfg M} {out : Bool}
    (h : runCfg t c = .inl out) : 1 ≤ t := by
  cases t with
  | zero => nomatch h
  | succ _ => omega

private theorem halted_pad {M : Machine} (b : Int) :
    forall {t : Nat} {c : Cfg M} {out : Bool}, runCfg t c = .inl out -> forall k : Nat,
      runCfg (t + k) c = .inl out ∧
      exactSteps (t + k) c = exactSteps t c ∧
      crossingSeq b (t + k) c = crossingSeq b t c ∧
      lastActiveWest b (t + k) c = lastActiveWest b t c
  | 0, _, _, h, _ => nomatch h
  | t + 1, c, out, h, k => by
    rw [show (t + 1) + k = (t + k) + 1 by omega]
    dsimp only [runCfg, exactSteps, crossingSeq, lastActiveWest] at h ⊢
    cases hs : c.step with
    | inl b0 =>
      rw [hs] at h; dsimp only at h ⊢
      exact ⟨h, rfl, rfl, rfl⟩
    | inr c' =>
      rw [hs] at h; dsimp only at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := halted_pad b h k
      exact ⟨h1, by rw [h2], by rw [h3], h4⟩

private theorem step_head_move_eq {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    exists d : Move, c'.head = d.apply c.head := by
  dsimp only [Cfg.step] at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl _ => rw [hδ] at hs; nomatch hs
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    rw [hδ] at hs; injection hs with hc'
    exact ⟨d, by rw [← hc']⟩

private theorem stepCrosses_unique {b1 b2 h : Int} (d : Move)
    (h1 : stepCrosses b1 h (d.apply h) = true) (h2 : stepCrosses b2 h (d.apply h) = true) : b1 = b2 := by
  dsimp only [stepCrosses] at h1 h2
  rw [decide_eq_true_eq] at h1
  rw [decide_eq_true_eq] at h2
  cases d <;> dsimp only [Move.apply] at h1 h2 <;> omega

private theorem sum_stepCrosses_le_one (h : Int) (d : Move) :
    forall {bs : List Int}, NoDup bs ->
      sumNat (bs.map (fun b => if stepCrosses b h (d.apply h) then 1 else 0)) ≤ 1
  | [], _ => by simp [sumNat]
  | b0 :: bs, ⟨hnb, hnd⟩ => by
    dsimp only [List.map, sumNat]
    cases hc0 : stepCrosses b0 h (d.apply h)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact sum_stepCrosses_le_one h d hnd
    · simp only [↓reduceIte]
      have hzero : bs.map (fun b => if stepCrosses b h (d.apply h) then 1 else 0) = bs.map (fun _ => 0) := by
        apply List.map_congr_left; intro b hb
        cases hcb : stepCrosses b h (d.apply h)
        · rfl
        · exact absurd (stepCrosses_unique d hcb hc0 ▸ hb) hnb
      rw [hzero, sumNat_const, Nat.zero_mul]; omega

private theorem exactSteps_le {M : Machine} : forall (t : Nat) (c : Cfg M), exactSteps t c ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [exactSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => have ih := exactSteps_le t c'; dsimp only; omega

/-- Cut-crossing conservation: across any `NoDup` list of tape cuts `bs`, the sum of crossing
counts over `t` steps from any configuration `c` is bounded by `exactSteps t c` (and hence by `t`). -/
theorem sum_crossings_le_steps {M : Machine} (bs : List Int) (hnd : NoDup bs) :
    forall (t : Nat) (c : Cfg M),
      sumNat (bs.map (fun b => (crossingSeq b t c).length)) ≤ exactSteps t c ∧
      exactSteps t c ≤ t
  | 0, c => by
    refine ⟨?_, Nat.le_refl 0⟩
    have hz : bs.map (fun b => (crossingSeq b 0 c).length) = bs.map (fun _ => 0) := rfl
    rw [hz, sumNat_const, Nat.zero_mul]; exact Nat.le_refl 0
  | t + 1, c => by
    refine ⟨?_, exactSteps_le (t + 1) c⟩
    dsimp only [crossingSeq, exactSteps]
    cases hs : c.step with
    | inl _ =>
      have hz : bs.map (fun b => ([] : List (Fin (M.q + 1))).length) = bs.map (fun _ => 0) := rfl
      rw [hz, sumNat_const, Nat.zero_mul]; dsimp only; omega
    | inr c' =>
      obtain ⟨d, hd⟩ := step_head_move_eq hs
      have ih := (sum_crossings_le_steps bs hnd t c').1
      have hsplit : bs.map (fun b => (if stepCrosses b c.head c'.head then c'.state :: crossingSeq b t c' else crossingSeq b t c').length) =
          bs.map (fun b => (if stepCrosses b c.head (d.apply c.head) then 1 else 0) + (crossingSeq b t c').length) := by
        apply List.map_congr_left; intro b _
        rw [hd]; cases stepCrosses b c.head (d.apply c.head) <;> simp <;> omega
      dsimp only
      change sumNat _ ≤ 1 + exactSteps t c'
      rw [hsplit, ← sumNat_add_map]
      have h1 := sum_stepCrosses_le_one c.head d hnd
      omega

def spliceTape {α : Type} (b : Int) (tW tE : Int -> α) (i : Int) : α :=
  if i ≤ b then tW i else tE i

def spliceCfg {M : Machine} (b : Int) (cW cE : Cfg M) (westActive : Bool) : Cfg M :=
  if westActive then
    { state := cW.state, head := cW.head, tape := spliceTape b cW.tape cE.tape }
  else
    { state := cE.state, head := cE.head, tape := spliceTape b cW.tape cE.tape }

private theorem runSteps_chain {M : Machine} (b : Int) :
    forall (k : Nat) (c0 c1 : Cfg M), runSteps k c0 = some c1 -> forall rem : Nat,
      runCfg (k + rem) c0 = runCfg rem c1 ∧
      exactSteps (k + rem) c0 = k + exactSteps rem c1 ∧
      crossingSeq b (k + rem) c0 = crossingSeq b k c0 ++ crossingSeq b rem c1 ∧
      (1 ≤ rem -> lastActiveWest b (k + rem) c0 = lastActiveWest b rem c1)
  | 0, c0, c1, hs, rem => by
    injection hs with heq; subst heq
    simp [Nat.zero_add, crossingSeq]
  | k + 1, c0, c1, hs, rem => by
    dsimp only [runSteps] at hs
    rw [show (k + 1) + rem = (k + rem) + 1 by omega]
    dsimp only [runCfg, exactSteps, crossingSeq, lastActiveWest]
    cases hst : c0.step with
    | inl _ => rw [hst] at hs; nomatch hs
    | inr c' =>
      rw [hst] at hs
      change runSteps k c' = some c1 at hs
      obtain ⟨h1, h2, h3, h4⟩ := runSteps_chain b k c' c1 hs rem
      refine ⟨h1, by change 1 + exactSteps (k + rem) c' = _; omega, ?_, h4⟩
      change (if stepCrosses b c0.head c'.head then c'.state :: crossingSeq b (k + rem) c' else crossingSeq b (k + rem) c') =
        (if stepCrosses b c0.head c'.head then c'.state :: crossingSeq b k c' else crossingSeq b k c') ++ crossingSeq b rem c1
      by_cases hsc : stepCrosses b c0.head c'.head = true <;> simp [hsc, h3]

private theorem west_excursion {M : Machine} (b : Int) :
    forall (t : Nat) (c : Cfg M) {out : Bool},
      c.head ≤ b -> runCfg t c = .inl out ->
      ((crossingSeq b t c = [] ∧ lastActiveWest b t c = true ∧
        forall tE : Int -> Fin (M.s + 3),
          let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
          runCfg t csp = .inl out ∧
          exactSteps t csp = exactSteps t c ∧
          crossingSeq b t csp = [] ∧
          lastActiveWest b t csp = true) ∨
       (exists (q1 : Fin (M.q + 1)) (cs' : List (Fin (M.q + 1))) (k : Nat) (c1 : Cfg M),
          1 ≤ k ∧ k < t ∧
          crossingSeq b t c = q1 :: cs' ∧
          c1.state = q1 ∧ c1.head = b + 1 ∧
          (forall i : Int, b < i -> c1.tape i = c.tape i) ∧
          runCfg (t - k) c1 = .inl out ∧
          exactSteps t c = k + exactSteps (t - k) c1 ∧
          crossingSeq b (t - k) c1 = cs' ∧
          lastActiveWest b (t - k) c1 = lastActiveWest b t c ∧
          forall tE : Int -> Fin (M.s + 3),
            let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
            let csp1 : Cfg M := { state := q1, head := b + 1, tape := spliceTape b c1.tape tE }
            runSteps k csp = some csp1 ∧ crossingSeq b k csp = [q1]))
  | 0, _, _, _, h => nomatch h
  | t + 1, c, out, hle, hrun => by
    dsimp only [runCfg] at hrun
    have htape_at_head : forall tE : Int -> Fin (M.s + 3), (spliceTape b c.tape tE) c.head = c.tape c.head := by
      intro tE; dsimp only [spliceTape]; exact ite_eq_left hle
    dsimp only [Cfg.step] at hrun
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b0 =>
      rw [hδ] at hrun; dsimp only at hrun; injection hrun with hb0; subst b0
      left
      have hc_step : c.step = .inl out := by dsimp only [Cfg.step]; rw [hδ]
      refine ⟨by simp [crossingSeq, hc_step], by simp [lastActiveWest, hc_step, hle], fun tE => ?_⟩
      let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
      have hsp_step : csp.step = .inl out := by
        dsimp only [csp, Cfg.step]; rw [htape_at_head tE, hδ]
      simp [runCfg, exactSteps, crossingSeq, lastActiveWest, hc_step, hsp_step, csp, hle]
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrun; dsimp only at hrun
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hc_step : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hsp_step : forall tE : Int -> Fin (M.s + 3),
          ({ state := c.state, head := c.head, tape := spliceTape b c.tape tE : Cfg M }).step =
          .inr { state := p, head := d.apply c.head, tape := spliceTape b c'.tape tE } := by
        intro tE; dsimp only [Cfg.step]; rw [htape_at_head tE, hδ]; change Sum.inr _ = Sum.inr _
        congr 1; congr 1; funext i; dsimp only [spliceTape, c']
        by_cases hi : i ≤ b
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by omega : ¬ (i = c.head))]
      have h_east_unchanged : forall i : Int, b < i -> c'.tape i = c.tape i := by
        intro i hi; dsimp only [c']; exact ite_eq_right (by omega : ¬ (i = c.head))
      by_cases hnext : c'.head ≤ b
      · have hnc : stepCrosses b c.head c'.head = false := by
          simp only [stepCrosses, decide_eq_false_iff_not]; omega
        rcases west_excursion b t c' hnext hrun with ⟨hcs0, hlw0, hsp0⟩ | ⟨q1, cs', k, c1, hk1, hkt, hcs1, hq1, hh1, he1, hr1, hex1, hc1, hlw1, hsp1⟩
        · left
          refine ⟨by simp [crossingSeq, hc_step, hnc, hcs0], by simp [lastActiveWest, hc_step, hlw0], fun tE => ?_⟩
          obtain ⟨sr, se, sc, sl⟩ := hsp0 tE
          have hst := hsp_step tE
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [runCfg]; rw [hst]; exact sr
          · dsimp only [exactSteps]; rw [hc_step, hst]; dsimp only [c'] at se ⊢; rw [se]
          · dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc sc ⊢; rw [ite_eq_right (by rw [hnc]; decide), sc]
          · dsimp only [lastActiveWest]; rw [hst]; exact sl
        · right
          refine ⟨q1, cs', k + 1, c1, by omega, by omega, ?_, hq1, hh1, fun i hi => (he1 i hi).trans (h_east_unchanged i hi), ?_, ?_, ?_, ?_, fun tE => ?_⟩
          · simp [crossingSeq, hc_step, hnc, hcs1]
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hr1
          · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega, hex1]; omega
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hc1
          · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega]; exact hlw1
          · obtain ⟨hrs, hcs_k⟩ := hsp1 tE
            have hst := hsp_step tE
            refine ⟨by dsimp only [runSteps]; rw [hst]; exact hrs, ?_⟩
            dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc hcs_k ⊢; rw [ite_eq_right (by rw [hnc]; decide), hcs_k]
      · have hcr_eq : c.head = b ∧ c'.head = b + 1 := by
          dsimp only [c'] at hnext ⊢; cases d <;> simp only [Move.apply] at hnext ⊢ <;> omega
        have hcr : stepCrosses b c.head c'.head = true := by
          simp only [stepCrosses, decide_eq_true_eq]; omega
        have ht_pos : 1 ≤ t := halted_pos hrun
        right
        refine ⟨p, crossingSeq b t c', 1, c', Nat.le_refl 1, by omega, ?_, rfl, hcr_eq.2, h_east_unchanged, ?_, ?_, ?_, ?_, fun tE => ?_⟩
        · simp [crossingSeq, hc_step, hcr]; rfl
        · simpa [show (t + 1) - 1 = t by omega] using hrun
        · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · simp [show (t + 1) - 1 = t by omega]
        · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · have hst := hsp_step tE
          refine ⟨by dsimp only [runSteps]; rw [hst]; dsimp only [c']; rw [← hcr_eq.2], ?_⟩
          dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hcr ⊢
          rw [ite_eq_left hcr]

private theorem east_excursion {M : Machine} (b : Int) :
    forall (t : Nat) (c : Cfg M) {out : Bool},
      b < c.head -> runCfg t c = .inl out ->
      ((crossingSeq b t c = [] ∧ lastActiveWest b t c = false ∧
        forall tW : Int -> Fin (M.s + 3),
          let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
          runCfg t csp = .inl out ∧
          exactSteps t csp = exactSteps t c ∧
          crossingSeq b t csp = [] ∧
          lastActiveWest b t csp = false) ∨
       (exists (q1 : Fin (M.q + 1)) (cs' : List (Fin (M.q + 1))) (k : Nat) (c1 : Cfg M),
          1 ≤ k ∧ k < t ∧
          crossingSeq b t c = q1 :: cs' ∧
          c1.state = q1 ∧ c1.head = b ∧
          (forall i : Int, i ≤ b -> c1.tape i = c.tape i) ∧
          runCfg (t - k) c1 = .inl out ∧
          exactSteps t c = k + exactSteps (t - k) c1 ∧
          crossingSeq b (t - k) c1 = cs' ∧
          lastActiveWest b (t - k) c1 = lastActiveWest b t c ∧
          forall tW : Int -> Fin (M.s + 3),
            let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
            let csp1 : Cfg M := { state := q1, head := b, tape := spliceTape b tW c1.tape }
            runSteps k csp = some csp1 ∧ crossingSeq b k csp = [q1]))
  | 0, _, _, _, h => nomatch h
  | t + 1, c, out, hgt, hrun => by
    dsimp only [runCfg] at hrun
    have hnot_le : ¬ (c.head ≤ b) := by omega
    have htape_at_head : forall tW : Int -> Fin (M.s + 3), (spliceTape b tW c.tape) c.head = c.tape c.head := by
      intro tW; dsimp only [spliceTape]; exact ite_eq_right hnot_le
    dsimp only [Cfg.step] at hrun
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b0 =>
      rw [hδ] at hrun; dsimp only at hrun; injection hrun with hb0; subst b0
      left
      have hc_step : c.step = .inl out := by dsimp only [Cfg.step]; rw [hδ]
      refine ⟨by simp [crossingSeq, hc_step], by simp [lastActiveWest, hc_step, hnot_le], fun tW => ?_⟩
      let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
      have hsp_step : csp.step = .inl out := by
        dsimp only [csp, Cfg.step]; rw [htape_at_head tW, hδ]
      simp [runCfg, exactSteps, crossingSeq, lastActiveWest, hc_step, hsp_step, csp, hnot_le]
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrun; dsimp only at hrun
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hc_step : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hsp_step : forall tW : Int -> Fin (M.s + 3),
          ({ state := c.state, head := c.head, tape := spliceTape b tW c.tape : Cfg M }).step =
          .inr { state := p, head := d.apply c.head, tape := spliceTape b tW c'.tape } := by
        intro tW; dsimp only [Cfg.step]; rw [htape_at_head tW, hδ]; change Sum.inr _ = Sum.inr _
        congr 1; congr 1; funext i; dsimp only [spliceTape, c']
        by_cases hi : i ≤ b
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right (by omega : ¬ (i = c.head))]
        · rw [ite_eq_right hi, ite_eq_right hi]
      have h_west_unchanged : forall i : Int, i ≤ b -> c'.tape i = c.tape i := by
        intro i hi; dsimp only [c']; exact ite_eq_right (by omega : ¬ (i = c.head))
      by_cases hnext : b < c'.head
      · have hnc : stepCrosses b c.head c'.head = false := by
          simp only [stepCrosses, decide_eq_false_iff_not]; omega
        rcases east_excursion b t c' hnext hrun with ⟨hcs0, hlw0, hsp0⟩ | ⟨q1, cs', k, c1, hk1, hkt, hcs1, hq1, hh1, hw1, hr1, hex1, hc1, hlw1, hsp1⟩
        · left
          refine ⟨by simp [crossingSeq, hc_step, hnc, hcs0], by simp [lastActiveWest, hc_step, hlw0], fun tW => ?_⟩
          obtain ⟨sr, se, sc, sl⟩ := hsp0 tW
          have hst := hsp_step tW
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [runCfg]; rw [hst]; exact sr
          · dsimp only [exactSteps]; rw [hc_step, hst]; dsimp only [c'] at se ⊢; rw [se]
          · dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc sc ⊢; rw [ite_eq_right (by rw [hnc]; decide), sc]
          · dsimp only [lastActiveWest]; rw [hst]; exact sl
        · right
          refine ⟨q1, cs', k + 1, c1, by omega, by omega, ?_, hq1, hh1, fun i hi => (hw1 i hi).trans (h_west_unchanged i hi), ?_, ?_, ?_, ?_, fun tW => ?_⟩
          · simp [crossingSeq, hc_step, hnc, hcs1]
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hr1
          · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega, hex1]; omega
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hc1
          · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega]; exact hlw1
          · obtain ⟨hrs, hcs_k⟩ := hsp1 tW
            have hst := hsp_step tW
            refine ⟨by dsimp only [runSteps]; rw [hst]; exact hrs, ?_⟩
            dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc hcs_k ⊢; rw [ite_eq_right (by rw [hnc]; decide), hcs_k]
      · have hcr_eq : c.head = b + 1 ∧ c'.head = b := by
          dsimp only [c'] at hnext ⊢; cases d <;> simp only [Move.apply] at hnext ⊢ <;> omega
        have hcr : stepCrosses b c.head c'.head = true := by
          simp only [stepCrosses, decide_eq_true_eq]; omega
        have ht_pos : 1 ≤ t := halted_pos hrun
        right
        refine ⟨p, crossingSeq b t c', 1, c', Nat.le_refl 1, by omega, ?_, rfl, hcr_eq.2, h_west_unchanged, ?_, ?_, ?_, ?_, fun tW => ?_⟩
        · simp [crossingSeq, hc_step, hcr]; rfl
        · simpa [show (t + 1) - 1 = t by omega] using hrun
        · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · simp [show (t + 1) - 1 = t by omega]
        · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · have hst := hsp_step tW
          refine ⟨by dsimp only [runSteps]; rw [hst]; dsimp only [c']; rw [← hcr_eq.2], ?_⟩
          dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hcr ⊢
          rw [ite_eq_left hcr]

private theorem splice_induction {M : Machine} (b : Int) :
    forall (cs : List (Fin (M.q + 1))) (westPhase : Bool)
      (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool),
      (if westPhase then c1.head ≤ b ∧ c2.head ≤ b else b < c1.head ∧ b < c2.head) ->
      runCfg t1 c1 = .inl out1 -> runCfg t2 c2 = .inl out2 ->
      crossingSeq b t1 c1 = cs -> crossingSeq b t2 c2 = cs ->
      (let hw := lastActiveWest b t1 c1
       lastActiveWest b t2 c2 = hw ∧
       runCfg (t1 + t2) (spliceCfg b c1 c2 westPhase) = .inl (if hw then out1 else out2) ∧
       runCfg (t1 + t2) (spliceCfg b c2 c1 westPhase) = .inl (if hw then out2 else out1) ∧
       crossingSeq b (t1 + t2) (spliceCfg b c1 c2 westPhase) = cs ∧
       lastActiveWest b (t1 + t2) (spliceCfg b c1 c2 westPhase) = hw ∧
       exactSteps (t1 + t2) (spliceCfg b c1 c2 westPhase) +
         exactSteps (t1 + t2) (spliceCfg b c2 c1 westPhase) =
         exactSteps t1 c1 + exactSteps t2 c2)
  | [], true, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases west_excursion b t1 c1 hheads.1 hr1 with ⟨_, hlw1, hsp1⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
    · rcases west_excursion b t2 c2 hheads.2 hr2 with ⟨_, hlw2, hsp2⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
      · obtain ⟨sr12, se12, sc12, sl12⟩ := hsp1 c2.tape
        obtain ⟨sr21, se21, _, _⟩ := hsp2 c1.tape
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b sr12 t2
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b sr21 t1
        have heq_t : t2 + t1 = t1 + t2 := by omega
        rw [heq_t] at pr21 pe21
        dsimp only [spliceCfg]
        rw [hlw1, hlw2]
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [↓reduceIte] using pr12
        · simpa only [↓reduceIte] using pr21
        · simpa only [↓reduceIte] using pc12.trans sc12
        · simpa only [↓reduceIte] using pl12.trans sl12
        · simp only [↓reduceIte]; rw [pe12, se12, pe21, se21]
      · rw [hcs2] at hbad; nomatch hbad
    · rw [hcs1] at hbad; nomatch hbad
  | [], false, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases east_excursion b t1 c1 hheads.1 hr1 with ⟨_, hlw1, hsp1⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
    · rcases east_excursion b t2 c2 hheads.2 hr2 with ⟨_, hlw2, hsp2⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
      · obtain ⟨sr21, se21, _, _⟩ := hsp1 c2.tape
        obtain ⟨sr12, se12, sc12, sl12⟩ := hsp2 c1.tape
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b sr12 t1
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b sr21 t2
        have heq_t : t2 + t1 = t1 + t2 := by omega
        rw [heq_t] at pr12 pe12 pc12 pl12
        dsimp only [spliceCfg]
        rw [hlw1, hlw2]
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pr12
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pr21
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pc12.trans sc12
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pl12.trans sl12
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [pe12, se12, pe21, se21]; omega
      · rw [hcs2] at hbad; nomatch hbad
    · rw [hcs1] at hbad; nomatch hbad
  | q :: cs, true, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases west_excursion b t1 c1 hheads.1 hr1 with ⟨hbad, _⟩ | ⟨q1, cs1', k1, c1', hk1, hkt1, hqcs1, hq1, hh1, he1, hr1', hex1, hc1', hlw1', hsp1⟩
    · rw [hcs1] at hbad; nomatch hbad
    · rcases west_excursion b t2 c2 hheads.2 hr2 with ⟨hbad, _⟩ | ⟨q2, cs2', k2, c2', hk2, hkt2, hqcs2, hq2, hh2, he2, hr2', hex2, hc2', hlw2', hsp2⟩
      · rw [hcs2] at hbad; nomatch hbad
      · rw [hcs1] at hqcs1; injection hqcs1 with hqq1 hcs_eq1; subst hqq1; subst hcs_eq1
        rw [hcs2] at hqcs2; injection hqcs2 with hqq2 hcs_eq2; subst hqq2; subst hcs_eq2
        have htape12 : spliceTape b c1'.tape c2.tape = spliceTape b c1'.tape c2'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi]
          · rw [ite_eq_right hi, ite_eq_right hi, he2 i (by omega)]
        have htape21 : spliceTape b c2'.tape c1.tape = spliceTape b c2'.tape c1'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi]
          · rw [ite_eq_right hi, ite_eq_right hi, he1 i (by omega)]
        obtain ⟨hrs12, hck12⟩ := hsp1 c2.tape
        obtain ⟨hrs21, hck21⟩ := hsp2 c1.tape
        have hmid12 : ({ state := q, head := b + 1, tape := spliceTape b c1'.tape c2.tape : Cfg M }) =
            spliceCfg b c1' c2' false := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte, hq2, hh2, htape12]
        have hmid21 : ({ state := q, head := b + 1, tape := spliceTape b c2'.tape c1.tape : Cfg M }) =
            spliceCfg b c2' c1' false := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte, hq1, hh1, htape21]
        have hsp_true12 : spliceCfg b c1 c2 true = { state := c1.state, head := c1.head, tape := spliceTape b c1.tape c2.tape } := by
          simp only [spliceCfg, ↓reduceIte]
        have hsp_true21 : spliceCfg b c2 c1 true = { state := c2.state, head := c2.head, tape := spliceTape b c2.tape c1.tape } := by
          simp only [spliceCfg, ↓reduceIte]
        rw [hmid12, ← hsp_true12] at hrs12; rw [← hsp_true12] at hck12
        rw [hmid21, ← hsp_true21] at hrs21
        have ih := splice_induction b cs false c1' c2' (t1 - k1) (t2 - k2) out1 out2
          (by simp [hh1, hh2]; omega) hr1' hr2' hc1' hc2'
        obtain ⟨ih_lw, ih_r12, ih_r21, ih_cs12, ih_lw12, ih_ex⟩ := ih
        have hrem_pos : 1 ≤ (t1 - k1) + (t2 - k2) := by omega
        obtain ⟨cr12, ce12, cc12, cl12⟩ := runSteps_chain b k1 (spliceCfg b c1 c2 true) (spliceCfg b c1' c2' false) hrs12 ((t1 - k1) + (t2 - k2))
        obtain ⟨cr21, ce21, _, _⟩ := runSteps_chain b k2 (spliceCfg b c2 c1 true) (spliceCfg b c2' c1' false) hrs21 ((t1 - k1) + (t2 - k2))
        have hr12_mid : runCfg (k1 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c1 c2 true) = .inl (if lastActiveWest b (t1 - k1) c1' then out1 else out2) :=
          cr12.trans ih_r12
        have hr21_mid : runCfg (k2 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c2 c1 true) = .inl (if lastActiveWest b (t1 - k1) c1' then out2 else out1) :=
          cr21.trans ih_r21
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b hr12_mid k2
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b hr21_mid k1
        have ht_eq1 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
        have ht_eq2 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
        rw [ht_eq1] at pr12 pe12 pc12 pl12; rw [ht_eq2] at pr21 pe21
        rw [← hlw1', ← hlw2']
        refine ⟨ih_lw, pr12, pr21, ?_, ?_, ?_⟩
        · rw [pc12, cc12, hck12, ih_cs12]; rfl
        · rw [pl12, cl12 hrem_pos, ih_lw12]
        · rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega
  | q :: cs, false, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases east_excursion b t1 c1 hheads.1 hr1 with ⟨hbad, _⟩ | ⟨q1, cs1', k1, c1', hk1, hkt1, hqcs1, hq1, hh1, hw1, hr1', hex1, hc1', hlw1', hsp1⟩
    · rw [hcs1] at hbad; nomatch hbad
    · rcases east_excursion b t2 c2 hheads.2 hr2 with ⟨hbad, _⟩ | ⟨q2, cs2', k2, c2', hk2, hkt2, hqcs2, hq2, hh2, hw2, hr2', hex2, hc2', hlw2', hsp2⟩
      · rw [hcs2] at hbad; nomatch hbad
      · rw [hcs1] at hqcs1; injection hqcs1 with hqq1 hcs_eq1; subst hqq1; subst hcs_eq1
        rw [hcs2] at hqcs2; injection hqcs2 with hqq2 hcs_eq2; subst hqq2; subst hcs_eq2
        have htape12 : spliceTape b c1.tape c2'.tape = spliceTape b c1'.tape c2'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi, hw1 i hi]
          · rw [ite_eq_right hi, ite_eq_right hi]
        have htape21 : spliceTape b c2.tape c1'.tape = spliceTape b c2'.tape c1'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi, hw2 i hi]
          · rw [ite_eq_right hi, ite_eq_right hi]
        obtain ⟨hrs21, hck21⟩ := hsp1 c2.tape
        obtain ⟨hrs12, hck12⟩ := hsp2 c1.tape
        have hmid12 : ({ state := q, head := b, tape := spliceTape b c1.tape c2'.tape : Cfg M }) =
            spliceCfg b c1' c2' true := by
          simp only [spliceCfg, ↓reduceIte, hq1, hh1, htape12]
        have hmid21 : ({ state := q, head := b, tape := spliceTape b c2.tape c1'.tape : Cfg M }) =
            spliceCfg b c2' c1' true := by
          simp only [spliceCfg, ↓reduceIte, hq2, hh2, htape21]
        have hsp_false12 : spliceCfg b c1 c2 false = { state := c2.state, head := c2.head, tape := spliceTape b c1.tape c2.tape } := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte]
        have hsp_false21 : spliceCfg b c2 c1 false = { state := c1.state, head := c1.head, tape := spliceTape b c2.tape c1.tape } := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte]
        rw [hmid12, ← hsp_false12] at hrs12; rw [← hsp_false12] at hck12
        rw [hmid21, ← hsp_false21] at hrs21
        have ih := splice_induction b cs true c1' c2' (t1 - k1) (t2 - k2) out1 out2
          (by simp [hh1, hh2]) hr1' hr2' hc1' hc2'
        obtain ⟨ih_lw, ih_r12, ih_r21, ih_cs12, ih_lw12, ih_ex⟩ := ih
        have hrem_pos : 1 ≤ (t1 - k1) + (t2 - k2) := by omega
        obtain ⟨cr12, ce12, cc12, cl12⟩ := runSteps_chain b k2 (spliceCfg b c1 c2 false) (spliceCfg b c1' c2' true) hrs12 ((t1 - k1) + (t2 - k2))
        obtain ⟨cr21, ce21, _, _⟩ := runSteps_chain b k1 (spliceCfg b c2 c1 false) (spliceCfg b c2' c1' true) hrs21 ((t1 - k1) + (t2 - k2))
        have hr12_mid : runCfg (k2 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c1 c2 false) = .inl (if lastActiveWest b (t1 - k1) c1' then out1 else out2) :=
          cr12.trans ih_r12
        have hr21_mid : runCfg (k1 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c2 c1 false) = .inl (if lastActiveWest b (t1 - k1) c1' then out2 else out1) :=
          cr21.trans ih_r21
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b hr12_mid k1
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b hr21_mid k2
        have ht_eq1 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
        have ht_eq2 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
        rw [ht_eq1] at pr12 pe12 pc12 pl12; rw [ht_eq2] at pr21 pe21
        rw [← hlw1', ← hlw2']
        refine ⟨ih_lw, pr12, pr21, ?_, ?_, ?_⟩
        · rw [pc12, cc12, hck12, ih_cs12]; rfl
        · rw [pl12, cl12 hrem_pos, ih_lw12]
        · rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega

/-- Hennie cut-and-paste splicing and exact step conservation: any two halting runs from
configurations `c1, c2` starting at or west of `b` with identical crossing sequence `cs` at `b`
have the same halting side `hw`, splice cleanly onto `spliceCfg b c1 c2 true` and `spliceCfg b c2 c1 true`
within `t1 + t2` steps, and satisfy `exactSteps(splice12) + exactSteps(splice21) = exactSteps(c1) + exactSteps(c2)`. -/
theorem hennie_cut_and_paste_and_step_conservation {M : Machine} (b : Int)
    (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool)
    (h1 : c1.head ≤ b) (h2 : c2.head ≤ b)
    (hr1 : runCfg t1 c1 = .inl out1) (hr2 : runCfg t2 c2 = .inl out2)
    (hcs : crossingSeq b t1 c1 = crossingSeq b t2 c2) :
    let hw := lastActiveWest b t1 c1
    lastActiveWest b t2 c2 = hw ∧
    runCfg (t1 + t2) (spliceCfg b c1 c2 true) = .inl (if hw then out1 else out2) ∧
    runCfg (t1 + t2) (spliceCfg b c2 c1 true) = .inl (if hw then out2 else out1) ∧
    crossingSeq b (t1 + t2) (spliceCfg b c1 c2 true) = crossingSeq b t1 c1 ∧
    lastActiveWest b (t1 + t2) (spliceCfg b c1 c2 true) = hw ∧
    exactSteps (t1 + t2) (spliceCfg b c1 c2 true) +
      exactSteps (t1 + t2) (spliceCfg b c2 c1 true) =
      exactSteps t1 c1 + exactSteps t2 c2 :=
  splice_induction b (crossingSeq b t1 c1) true c1 c2 t1 t2 out1 out2 ⟨h1, h2⟩ hr1 hr2 rfl hcs.symm

private theorem testBit_add_two_pow : forall (k u v i : Nat), u < 2 ^ k ->
    (u + 2 ^ k * v).testBit i = (if i < k then u.testBit i else v.testBit (i - k))
  | 0, u, v, i, hu => by
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp
  | k + 1, u, v, 0, hu => by
    have hev : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by
      calc 2 ^ (k + 1) * v = (2 ^ k * 2) * v := by rw [Nat.pow_succ]
      _ = (2 * 2 ^ k) * v := by rw [Nat.mul_comm (2 ^ k) 2]
      _ = 2 * (2 ^ k * v) := by rw [Nat.mul_assoc]
    rw [Nat.pow_succ] at hu
    rw [hev]; simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
    have hmod : (u + 2 * (2 ^ k * v)) % 2 = u % 2 := by omega
    rw [hmod]
  | k + 1, u, v, i + 1, hu => by
    have hev : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by
      calc 2 ^ (k + 1) * v = (2 ^ k * 2) * v := by rw [Nat.pow_succ]
      _ = (2 * 2 ^ k) * v := by rw [Nat.mul_comm (2 ^ k) 2]
      _ = 2 * (2 ^ k * v) := by rw [Nat.mul_assoc]
    rw [Nat.pow_succ] at hu
    rw [hev, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (u + 2 * (2 ^ k * v)) / 2 = u / 2 + 2 ^ k * v := by omega
    have hu' : u / 2 < 2 ^ k := by omega
    rw [hdiv, testBit_add_two_pow k (u / 2) v i hu']
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left (by omega : i + 1 < k + 1)]
    · rw [ite_eq_right hik, ite_eq_right (by omega : ¬ (i + 1 < k + 1)),
          show (i + 1) - (k + 1) = i - k by omega]

private theorem testBit_eq_of_mod_two_pow {n1 n2 k i : Nat} (hi : i < k)
    (hmod : n1 % 2 ^ k = n2 % 2 ^ k) : n1.testBit i = n2.testBit i := by
  have hd1 : n1 = n1 % 2 ^ k + 2 ^ k * (n1 / 2 ^ k) := (Nat.mod_add_div n1 (2 ^ k)).symm
  have hd2 : n2 = n2 % 2 ^ k + 2 ^ k * (n2 / 2 ^ k) := (Nat.mod_add_div n2 (2 ^ k)).symm
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt1 : n1 % 2 ^ k < 2 ^ k := Nat.mod_lt n1 hpos
  have hlt2 : n2 % 2 ^ k < 2 ^ k := Nat.mod_lt n2 hpos
  conv => lhs; rw [hd1]
  conv => rhs; rw [hd2]
  rw [testBit_add_two_pow k _ _ i hlt1, testBit_add_two_pow k _ _ i hlt2,
      ite_eq_left hi, ite_eq_left hi, hmod]

private theorem two_pow_le_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-- Binary prefix agreement and exact dyadic splice identity on `Machine.init`: any `n1, n2 >= 2 ^ (b + 1)`
congruent mod `2 ^ (b + 1)` agree across all cells `i <= b`, and for all `u1, u2 < 2 ^ (b + 1)` and `v1, v2 >= 1`,
`M.init (u1 + 2 ^ (b + 1) * v2)` equals `spliceCfg (b : Int) (M.init (u1 + 2 ^ (b + 1) * v1)) (M.init (u2 + 2 ^ (b + 1) * v2)) true`. -/
theorem init_prefix_agree_and_dyadic_splice (M : Machine) (b : Nat) :
    (forall {n1 n2 : Nat}, 2 ^ (b + 1) ≤ n1 -> 2 ^ (b + 1) ≤ n2 ->
      n1 % 2 ^ (b + 1) = n2 % 2 ^ (b + 1) ->
      forall i : Int, i ≤ (b : Int) -> (M.init n1).tape i = (M.init n2).tape i) ∧
    (forall {u1 u2 v1 v2 : Nat}, u1 < 2 ^ (b + 1) -> u2 < 2 ^ (b + 1) -> 1 ≤ v1 -> 1 ≤ v2 ->
      M.init (u1 + 2 ^ (b + 1) * v2) =
        spliceCfg (b : Int) (M.init (u1 + 2 ^ (b + 1) * v1)) (M.init (u2 + 2 ^ (b + 1) * v2)) true) := by
  have hpref : forall {n1 n2 : Nat}, 2 ^ (b + 1) ≤ n1 -> 2 ^ (b + 1) ≤ n2 ->
      n1 % 2 ^ (b + 1) = n2 % 2 ^ (b + 1) ->
      forall i : Int, i ≤ (b : Int) -> (M.init n1).tape i = (M.init n2).tape i := by
    intro n1 n2 hn1 hn2 hmod i hi
    dsimp only [Machine.init]
    by_cases hi0 : 0 ≤ i
    · have hit : i.toNat < b + 1 := by omega
      have hp_le : 2 ^ i.toNat ≤ 2 ^ (b + 1) := two_pow_mono_aux hit
      have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n1 := ⟨hi0, Nat.le_trans hp_le hn1⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n2 := ⟨hi0, Nat.le_trans hp_le hn2⟩
      rw [ite_eq_left hc1, ite_eq_left hc2, testBit_eq_of_mod_two_pow hit hmod]
    · have hc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n1) := fun h => hi0 h.1
      have hc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n2) := fun h => hi0 h.1
      rw [ite_eq_right hc1, ite_eq_right hc2]
  refine ⟨hpref, ?_⟩
  intro u1 u2 v1 v2 hu1 hu2 hv1 hv2
  dsimp only [spliceCfg, ↓reduceIte, Machine.init]
  congr 1; funext i; dsimp only [spliceTape]
  by_cases hi : i ≤ (b : Int)
  · rw [ite_eq_left hi]
    have hge_s : 2 ^ (b + 1) ≤ u1 + 2 ^ (b + 1) * v2 := by
      have hm : 2 ^ (b + 1) * 1 ≤ 2 ^ (b + 1) * v2 := Nat.mul_le_mul_left _ hv2; omega
    have hge_1 : 2 ^ (b + 1) ≤ u1 + 2 ^ (b + 1) * v1 := by
      have hm : 2 ^ (b + 1) * 1 ≤ 2 ^ (b + 1) * v1 := Nat.mul_le_mul_left _ hv1; omega
    have hmod : (u1 + 2 ^ (b + 1) * v2) % 2 ^ (b + 1) = (u1 + 2 ^ (b + 1) * v1) % 2 ^ (b + 1) := by
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    exact hpref hge_s hge_1 hmod i hi
  · rw [ite_eq_right hi]
    have hi0 : 0 ≤ i := by omega
    have hit : b + 1 ≤ i.toNat := by omega
    have hsplit_pow : 2 ^ i.toNat = 2 ^ (b + 1) * 2 ^ (i.toNat - (b + 1)) := by
      rw [← Nat.pow_add, show (b + 1) + (i.toNat - (b + 1)) = i.toNat by omega]
    have hbound_iff : forall {u : Nat}, u < 2 ^ (b + 1) ->
        (2 ^ i.toNat ≤ u + 2 ^ (b + 1) * v2 ↔ 2 ^ (i.toNat - (b + 1)) ≤ v2) := by
      intro u hu; rw [hsplit_pow]; constructor
      · intro hle
        refine Classical.byContradiction fun hlt => ?_
        have hv_le : v2 + 1 ≤ 2 ^ (i.toNat - (b + 1)) := by omega
        have hm := Nat.mul_le_mul_left (2 ^ (b + 1)) hv_le
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      · intro hv_ge
        have hm := Nat.mul_le_mul_left (2 ^ (b + 1)) hv_ge; omega
    by_cases hv_big : 2 ^ (i.toNat - (b + 1)) ≤ v2
    · have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ u1 + 2 ^ (b + 1) * v2 := ⟨hi0, (hbound_iff hu1).mpr hv_big⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ u2 + 2 ^ (b + 1) * v2 := ⟨hi0, (hbound_iff hu2).mpr hv_big⟩
      rw [ite_eq_left hc1, ite_eq_left hc2,
          testBit_add_two_pow (b + 1) u1 v2 i.toNat hu1,
          testBit_add_two_pow (b + 1) u2 v2 i.toNat hu2]
      simp only [ite_eq_right (by omega : ¬ (i.toNat < b + 1))]
    · have hc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ u1 + 2 ^ (b + 1) * v2) := fun h => hv_big ((hbound_iff hu1).mp h.2)
      have hc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ u2 + 2 ^ (b + 1) * v2) := fun h => hv_big ((hbound_iff hu2).mp h.2)
      rw [ite_eq_right hc1, ite_eq_right hc2]
where
  two_pow_mono_aux {a c : Nat} (h : a < c) : 2 ^ a ≤ 2 ^ c := two_pow_le_mono (Nat.le_of_lt h)

def geomSum (R : Nat) : Nat -> Nat
  | 0 => 1
  | L + 1 => geomSum R L + R ^ (L + 1)

def allFin : (N : Nat) -> List (Fin N)
  | 0 => []
  | N + 1 => ⟨0, Nat.succ_pos N⟩ :: (allFin N).map (fun x => ⟨x.val + 1, by omega⟩)

def prependAll {α : Type} : List α -> List (List α) -> List (List α)
  | [], _ => []
  | a :: as, ws => ws.map (a :: ·) ++ prependAll as ws

def allStateWords (M : Machine) : Nat -> List (List (Fin (M.q + 1)))
  | 0 => [[]]
  | k + 1 => prependAll (allFin (M.q + 1)) (allStateWords M k)

def allStateWordsUpTo (M : Machine) : Nat -> List (List (Fin (M.q + 1)))
  | 0 => allStateWords M 0
  | L + 1 => allStateWordsUpTo M L ++ allStateWords M (L + 1)

def IsDyadicFoolingSet (f : Nat -> Bool) (b : Nat) (pairs : List (Nat × Nat)) : Prop :=
  NoDup pairs ∧
  (forall p, p ∈ pairs -> p.1 < 2 ^ (b + 1) ∧ 1 ≤ p.2) ∧
  (forall p1 p2, p1 ∈ pairs -> p2 ∈ pairs -> p1 ≠ p2 ->
    f (p1.1 + 2 ^ (b + 1) * p1.2) = f (p2.1 + 2 ^ (b + 1) * p2.2) ->
      f (p1.1 + 2 ^ (b + 1) * p2.2) ≠ f (p1.1 + 2 ^ (b + 1) * p1.2) ∨
      f (p2.1 + 2 ^ (b + 1) * p1.2) ≠ f (p2.1 + 2 ^ (b + 1) * p2.2))

private theorem allFin_length : forall N : Nat, (allFin N).length = N
  | 0 => rfl
  | N + 1 => by simp [allFin, allFin_length N]

private theorem mem_allFin : forall (N : Nat) (x : Fin N), x ∈ allFin N
  | 0, ⟨_, h⟩ => nomatch h
  | N + 1, ⟨0, _⟩ => List.mem_cons_self
  | N + 1, ⟨v + 1, hv⟩ => by
    dsimp only [allFin]
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin N _, rfl⟩)

private theorem prependAll_length {α : Type} : forall (as : List α) (ws : List (List α)),
    (prependAll as ws).length = as.length * ws.length
  | [], _ => by simp [prependAll]
  | _ :: as, ws => by
    simp only [prependAll, List.length_append, List.length_map, prependAll_length as ws, List.length]
    rw [Nat.succ_mul]; omega

private theorem mem_prependAll {α : Type} {a : α} {w : List α} :
    forall {as : List α} {ws : List (List α)}, a ∈ as -> w ∈ ws -> (a :: w) ∈ prependAll as ws
  | [], _, ha, _ => nomatch ha
  | x :: as, ws, ha, hw => by
    dsimp only [prependAll]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    · exact List.mem_append_right _ (mem_prependAll hmem hw)

private theorem allStateWords_spec (M : Machine) : forall k : Nat,
    (allStateWords M k).length = (M.q + 1) ^ k ∧
    forall w : List (Fin (M.q + 1)), w.length = k -> w ∈ allStateWords M k
  | 0 => ⟨rfl, fun w hw => by cases w with | nil => exact List.mem_cons_self | cons _ _ => simp at hw⟩
  | k + 1 => by
    obtain ⟨hlen, hmem⟩ := allStateWords_spec M k
    refine ⟨?_, ?_⟩
    · dsimp only [allStateWords]; rw [prependAll_length, allFin_length, hlen, Nat.pow_succ, Nat.mul_comm]
    · intro w hw; cases w with
      | nil => simp at hw
      | cons q ws =>
        dsimp only [allStateWords]
        exact mem_prependAll (mem_allFin (M.q + 1) q) (hmem ws (by simp at hw; exact hw))

private theorem allStateWordsUpTo_spec (M : Machine) : forall L : Nat,
    (allStateWordsUpTo M L).length = geomSum (M.q + 1) L ∧
    forall w : List (Fin (M.q + 1)), w.length ≤ L -> w ∈ allStateWordsUpTo M L
  | 0 => by
    obtain ⟨hlen, hmem⟩ := allStateWords_spec M 0
    exact ⟨hlen, fun w hw => hmem w (by omega)⟩
  | L + 1 => by
    obtain ⟨ih_len, ih_mem⟩ := allStateWordsUpTo_spec M L
    obtain ⟨k_len, k_mem⟩ := allStateWords_spec M (L + 1)
    refine ⟨by dsimp only [allStateWordsUpTo, geomSum]; rw [List.length_append, ih_len, k_len], ?_⟩
    intro w hw; dsimp only [allStateWordsUpTo]
    by_cases hle : w.length ≤ L
    · exact List.mem_append_left _ (ih_mem w hle)
    · exact List.mem_append_right _ (k_mem w (by omega))

/-- Fooling-set crossing-sequence lower bound: on any dyadic fooling set `pairs` across cut `b`,
paired `(crossingSeq, f)` profiles are pairwise distinct, so bounding all crossing sequences on
`pairs` by length `L` forces `pairs.length <= 2 * geomSum (M.q + 1) L`. -/
theorem fooling_set_crossing_lower_bound {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hcomp : Computes M f T) (b : Nat) (pairs : List (Nat × Nat)) (L : Nat)
    (hfool : IsDyadicFoolingSet f b pairs)
    (hlen : forall p, p ∈ pairs ->
      (crossingSeq (b : Int) (T (p.1 + 2 ^ (b + 1) * p.2)) (M.init (p.1 + 2 ^ (b + 1) * p.2))).length ≤ L) :
    pairs.length ≤ 2 * geomSum (M.q + 1) L := by
  rcases hfool with ⟨hnd, hdom, hrect⟩
  let prof (p : Nat × Nat) : List (Fin (M.q + 1)) × Bool :=
    let n := p.1 + 2 ^ (b + 1) * p.2
    (crossingSeq (b : Int) (T n) (M.init n), f n)
  have hinj : forall p1 p2, p1 ∈ pairs -> p2 ∈ pairs -> prof p1 = prof p2 -> p1 = p2 := by
    intro p1 p2 hp1 hp2 heq
    refine Classical.byContradiction fun hne => ?_
    injection heq with hcs hf_eq
    obtain ⟨hu1, hv1⟩ := hdom p1 hp1
    obtain ⟨hu2, hv2⟩ := hdom p2 hp2
    let n11 := p1.1 + 2 ^ (b + 1) * p1.2
    let n22 := p2.1 + 2 ^ (b + 1) * p2.2
    let n12 := p1.1 + 2 ^ (b + 1) * p2.2
    let n21 := p2.1 + 2 ^ (b + 1) * p1.2
    have hr1 : runCfg (T n11) (M.init n11) = .inl (f n11) := (run_eq_runCfg M n11 (T n11)).symm.trans (hcomp n11)
    have hr2 : runCfg (T n22) (M.init n22) = .inl (f n22) := (run_eq_runCfg M n22 (T n22)).symm.trans (hcomp n22)
    have hhead1 : (M.init n11).head ≤ (b : Int) := by dsimp only [Machine.init]; omega
    have hhead2 : (M.init n22).head ≤ (b : Int) := by dsimp only [Machine.init]; omega
    obtain ⟨_, hsp12, hsp21, _, _, _⟩ := hennie_cut_and_paste_and_step_conservation (b : Int)
      (M.init n11) (M.init n22) (T n11) (T n22) (f n11) (f n22) hhead1 hhead2 hr1 hr2 hcs
    have hinit12 := (init_prefix_agree_and_dyadic_splice M b).2 hu1 hu2 hv1 hv2
    have hinit21 := (init_prefix_agree_and_dyadic_splice M b).2 hu2 hu1 hv2 hv1
    rw [← hinit12, ← run_eq_runCfg M n12, ← hf_eq] at hsp12
    rw [← hinit21, ← run_eq_runCfg M n21, ← hf_eq] at hsp21
    have hout12 : (if lastActiveWest (b : Int) (T n11) (M.init n11) then f n11 else f n11) = f n11 := by
      cases lastActiveWest (b : Int) (T n11) (M.init n11) <;> rfl
    rw [hout12] at hsp12 hsp21
    have hf12 : f n12 = f n11 := run_halted_unique (hcomp n12) hsp12
    have hf21 : f n21 = f n22 := (run_halted_unique (hcomp n21) hsp21).trans hf_eq
    rcases hrect p1 p2 hp1 hp2 hne hf_eq with hbad1 | hbad2
    · exact hbad1 hf12
    · exact hbad2 hf21
  have hnd_prof : NoDup (pairs.map prof) := noDup_map_of_inj_on prof hnd hinj
  obtain ⟨u_len, u_mem⟩ := allStateWordsUpTo_spec M L
  let univ : List (List (Fin (M.q + 1)) × Bool) :=
    (allStateWordsUpTo M L).map (·, false) ++ (allStateWordsUpTo M L).map (·, true)
  have hsub : forall q, q ∈ pairs.map prof -> q ∈ univ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hw_mem := u_mem _ (hlen p hp)
    dsimp only [prof, univ]
    cases f (p.1 + 2 ^ (b + 1) * p.2)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hw_mem, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hw_mem, rfl⟩)
  have hle := noDup_subset_length_le (pairs.map prof) univ hnd_prof hsub
  simp only [List.length_map, univ, List.length_append, u_len] at hle
  omega

end Rule30CrossingSequences

/-! ### Carried from the kit, newer than the verifier's commit: finite sums, from Rule30PeriodTwoLadder -/

namespace Rule30PeriodTwoLadder

/-- `sumBelow f N = f 0 + ⋯ + f (N - 1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_add_distrib (f g : Nat → Nat) : ∀ n,
    sumBelow (fun k => f k + g k) n = sumBelow f n + sumBelow g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumBelow]
    rw [sumBelow_add_distrib f g n]; omega

theorem sumBelow_comm (f : Nat → Nat → Nat) (N : Nat) : ∀ M,
    sumBelow (fun y => sumBelow (fun X => f y X) N) M =
      sumBelow (fun X => sumBelow (fun y => f y X) M) N
  | 0 => by
    simp only [sumBelow]
    have : ∀ n, sumBelow (fun _ => 0) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [sumBelow, ih]
    exact (this N).symm
  | M + 1 => by
    simp only [sumBelow]
    rw [sumBelow_comm f N M, ← sumBelow_add_distrib]

theorem sumBelow_const (c : Nat) : ∀ n, sumBelow (fun _ => c) n = n * c
  | 0 => by simp [sumBelow]
  | n + 1 => by simp only [sumBelow]; rw [sumBelow_const c n, Nat.succ_mul]

/-- If `n` terms sum to at least `n * c`, one of them is at least `c`. -/
theorem exists_le_of_mul_le_sumBelow {f : Nat → Nat} {n c : Nat} (h : n * c ≤ sumBelow f n)
    (hn : 1 ≤ n) : ∃ i, i < n ∧ c ≤ f i := by
  refine Classical.byContradiction fun hno => ?_
  have hlt : ∀ i, i < n → f i + 1 ≤ c := fun i hi =>
    Nat.succ_le_of_lt (Nat.lt_of_not_le fun hc => hno ⟨i, hi, hc⟩)
  have h1 : ∀ m, m ≤ n → sumBelow (fun i => f i + 1) m ≤ sumBelow (fun _ => c) m := by
    intro m hm
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      simp only [sumBelow]; have := ih (by omega); have := hlt m (by omega); omega
  have := h1 n (Nat.le_refl n)
  rw [sumBelow_add_distrib, sumBelow_const, sumBelow_const] at this
  omega

theorem sumBelow_le_sumBelow {f g : Nat → Nat} :
    ∀ N : Nat, (∀ k < N, f k ≤ g k) → sumBelow f N ≤ sumBelow g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => by
    simp only [sumBelow]
    have ih := sumBelow_le_sumBelow N (fun k hk => h k (by omega))
    have hN := h N (by omega)
    omega

end Rule30PeriodTwoLadder

/-! ### Carried from the kit, newer than the verifier's commit: bit lengths, from Rule30Problem3Bounds -/

namespace Rule30Problem3Bounds
open Ruliology.CellularAutomata.Rule30Problem3Bounds

theorem two_mul_le_two_pow : ∀ m : Nat, 1 ≤ m → 2 * m ≤ 2 ^ m
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | m + 2, _ => by have := two_mul_le_two_pow (m + 1) (by omega); rw [Nat.pow_succ]; omega

/-- `bitLen n = m + 1` exactly when `2 ^ m ≤ n < 2 ^ (m + 1)`. -/
theorem bitLen_eq_succ {n m : Nat} (h1 : 2 ^ m ≤ n) (h2 : n < 2 ^ (m + 1)) : bitLen n = m + 1 := by
  have a : bitLen n ≤ m + 1 := by
    refine Nat.le_of_not_lt fun h => ?_
    have := two_pow_le_of_lt_bitLen h; omega
  have b : m < bitLen n := by
    have := lt_two_pow_bitLen n
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  omega

theorem bitLen_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLen n := by
  unfold bitLen; split <;> omega

theorem two_pow_bitLen_pred_le {n : Nat} (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n :=
  two_pow_le_of_lt_bitLen (by have := bitLen_pos hn; omega)

theorem bitLen_add_two_pow {k t : Nat} (ht : t < 2 ^ k) : bitLen (t + 2 ^ k) = k + 1 :=
  bitLen_eq_succ (by omega) (by rw [Nat.pow_succ]; omega)

/-- Low digits below `2 ^ E` leave the length alone: `bitLen (t + 2 ^ E * x) = E + bitLen x`. -/
theorem bitLen_add_two_pow_mul {t E x : Nat} (ht : t < 2 ^ E) (hx : 1 ≤ x) :
    bitLen (t + 2 ^ E * x) = E + bitLen x := by
  have h1 := two_pow_bitLen_pred_le hx
  have h2 := lt_two_pow_bitLen x
  have hb := bitLen_pos hx
  rw [show E + bitLen x = (E + (bitLen x - 1)) + 1 by omega]
  apply bitLen_eq_succ
  · rw [Nat.pow_add]; have := Nat.mul_le_mul_left (2 ^ E) h1; omega
  · rw [show E + (bitLen x - 1) + 1 = E + bitLen x by omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ E) (show x + 1 ≤ 2 ^ bitLen x by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem bitLen_mono {m n : Nat} (h : m ≤ n) : bitLen m ≤ bitLen n := by
  by_cases hm : m = 0
  · subst hm; simp [bitLen]
  have h1 := two_pow_bitLen_pred_le (n := m) (by omega)
  have h2 := lt_two_pow_bitLen n
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1
    (show 2 ^ (bitLen m - 1) < 2 ^ bitLen n by omega)
  have := bitLen_pos (n := m) (by omega); omega

theorem bitLen_mul_le (m n : Nat) : bitLen (m * n) ≤ bitLen m + bitLen n := by
  refine Nat.le_of_not_lt fun h => ?_
  have h1 := two_pow_le_of_lt_bitLen h
  have h2 := Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitLen m) (lt_two_pow_bitLen n)
  rw [← Nat.pow_add] at h2; omega

theorem bitLen_pow_le (b : Nat) : ∀ j, bitLen (b ^ j) ≤ j * bitLen b + 1
  | 0 => by simp [bitLen]
  | j + 1 => by
    have := bitLen_mul_le (b ^ j) b
    rw [Nat.pow_succ]; have := bitLen_pow_le b j; rw [Nat.succ_mul]; omega

theorem bitLen_four_mul {n : Nat} (hn : 1 ≤ n) : bitLen (4 * n) = bitLen n + 2 := by
  have h1 := two_pow_bitLen_pred_le hn
  have hb := bitLen_pos hn
  have := bitLen_eq_succ (n := 4 * n) (m := bitLen n + 1)
    (by rw [show bitLen n + 1 = (bitLen n - 1) + 2 by omega, Nat.pow_add]; omega)
    (by rw [show bitLen n + 1 + 1 = bitLen n + 2 by omega, Nat.pow_add]
        have := lt_two_pow_bitLen n; omega)
  omega

/-- Every linear function eventually stays below `2 ^ w`. -/
theorem exists_mul_add_lt_two_pow (A B : Nat) : ∃ W, ∀ w, W ≤ w → A * w + B < 2 ^ w := by
  obtain ⟨S, hS⟩ := exists_add_two_pow_le_two_pow 2
  refine ⟨S + A + B + 1, fun w hw => ?_⟩
  have h := hS w (by omega)
  have e : (w + 2) ^ 2 = w * w + 4 * w + 4 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h1 : (A + B + 1) * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
  have h2 : (A + B + 1) * w = A * w + B * w + w := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h3 : B ≤ B * w := Nat.le_mul_of_pos_right B (by omega)
  omega

end Rule30Problem3Bounds

/-! ### Carried from the kit, newer than the verifier's commit: the first black tick of a right diagonal, from Rule30RightPeriods -/

namespace Rule30RightPeriods
open Ruliology.CellularAutomata.Rule30Diagonals Ruliology.CellularAutomata.Rule30RightPeriods

/-- Diagonal `j` is black at tick `(j + 1) / 2`, the first tick inside the light cone; for `j = 0`
it is black throughout. -/
theorem R_first_black (j : Nat) : R j ((j + 1) / 2) = true := by
  cases j with
  | zero => exact R_zero _
  | succ j => exact R_half (by omega)

/-- Two diagonals that agree up to both first black ticks have the same first black tick. -/
theorem first_black_eq_of_agree {j k : Nat}
    (agree : ∀ t, t ≤ max ((j + 1) / 2) ((k + 1) / 2) → R j t = R k t) :
    (j + 1) / 2 = (k + 1) / 2 := by
  rcases Nat.lt_trichotomy ((j + 1) / 2) ((k + 1) / 2) with h | h | h
  · have e := agree ((j + 1) / 2) (Nat.le_max_left _ _)
    rw [R_first_black, R_lt (by omega)] at e
    exact absurd e (by decide)
  · exact h
  · have e := agree ((k + 1) / 2) (Nat.le_max_right _ _)
    rw [R_first_black, R_lt (by omega)] at e
    exact absurd e (by decide)

end Rule30RightPeriods

/-!
# Rule 30 curves at logarithmic depth

Row `n` of the single seed spans the sites `-n, …, n`. With `ℓ = bitLen n`, read the cell `ℓ` sites
in from one edge of row `n`: `eastCurve n = R ℓ n`, the cell at site `n - ℓ`, and
`westCurve n = D ℓ n`, the cell at site `ℓ - n`. Every fixed diagonal is computed in constant or
logarithmic time. A depth that grows with the bit length is not.

* `eastCurve_encodes_center`: `eastCurve (2 ^ (ℓ - 1) + ℓ) = center ℓ` for `ℓ ≥ 4`.
* `bounded_depth_of_automatic`, `unbounded_depth_not_automatic`: for a depth `g` with `g ℓ ≤ ℓ`, the
  cell `g (bitLen n)` sites in from the right edge of row `n` is automatic in some base only if `g`
  is bounded. So `eastCurve` is automatic in no base (`not_isRadixAutomatic_eastCurve`).
* `eastCurve_every_scale`: let a machine of `Rule30Problem3` compute `eastCurve` within `T` steps.
  For every `L` and `m ≥ 2` some `k` with `m ≤ k < 2 * m` has
  `(L + 1) * (m - 2 * geomSum (q + 1) L) ≤ T (foolingInput k)`, where `foolingInput k` has bit
  length `2 * k`. With `L + 1` about `log_(q + 1) (m / 4)` this is of order `ℓ log ℓ` on some input
  of every bit length range `[2 m, 4 m)`.
* `eastCurve_not_linear`: no such machine runs within `C * bitLen n + C` steps.
* `not_isRadixAutomatic_westCurve`: `westCurve` is not `2`-automatic.

The proofs pump zero digits between the low digits and the high part of an input
(`finite_radix_kernel_pumps_zeros`). In the east, diagonal `j` enters the light cone at tick
`(j + 1) / 2` (`Rule30RightPeriods.R_first_black`), below its period `2 ^ ((2 * j + 1) / 3)`, so two
pumped inputs that read the same give two depths with the same first black tick. For the time bound
the inputs `k + 2 ^ (2 * k - 1)` form a dyadic fooling set at each cut between `m` and `2 * m`, and
`Rule30CrossingSequences.fooling_set_crossing_lower_bound` applies. In the west, a period `2 ^ e`
of one diagonal passes to the pumped depths and meets `Rule30LeftAntiPeriod.D_pair_period_bound`.

The time bound is for the moving site `n - bitLen n`. Nothing here bounds the time to compute the
centre column itself.
-/

namespace Rule30LogDepthCurves

open Ruliology.CellularAutomata.Rule30Diagonals Ruliology.CellularAutomata.Rule30RightPeriods
open Rule30Submission.Rule30RightPeriods
open Rule30Submission.Rule30UniversalRadixAutomaticity (IsRadixAutomatic HasFiniteRadixKernel)
open Ruliology.CellularAutomata.Rule30Problem3Bounds (bitLen lt_two_pow_bitLen two_pow_le_of_lt_bitLen)
open Rule30Submission.Rule30Problem3Bounds (bitLen_pos two_pow_bitLen_pred_le bitLen_add_two_pow bitLen_add_two_pow_mul bitLen_mono bitLen_pow_le bitLen_four_mul exists_mul_add_lt_two_pow two_mul_le_two_pow)
open Rule30Submission.Rule30SuperluminalWaves (fact fact_pos dvd_fact)
open Ruliology.CellularAutomata.Rule30Jen (cell)

/-! ### Pumping zero digits -/

section Pump

variable {b : Nat} (hb : 2 ≤ b) {m : Nat} (G : Fin (m + 1) → Nat → Bool)
  (tr : Fin (m + 1) → Fin b → Fin (m + 1))

/-- The kernel state after reading the `a` lowest base-`b` digits of `t`. -/
def readDigits : Fin (m + 1) → Nat → Nat → Fin (m + 1)
  | s, _, 0 => s
  | s, t, a + 1 => readDigits (tr s ⟨t % b, Nat.mod_lt t (by omega)⟩) (t / b) a

/-- The kernel state after reading `z` zero digits. -/
def readZeros : Fin (m + 1) → Nat → Fin (m + 1)
  | s, 0 => s
  | s, z + 1 => readZeros (tr s ⟨0, by omega⟩) z

variable {G tr}

theorem kernel_read_low_digits (law : ∀ s (d : Fin b) n, G s (b * n + d.val) = G (tr s d) n) :
    ∀ (a : Nat) (s : Fin (m + 1)) (t u : Nat), t < b ^ a →
      G s (t + b ^ a * u) = G (readDigits hb tr s t a) u
  | 0, s, t, u, h => by
    have : t = 0 := by simp at h; omega
    subst this; simp [readDigits]
  | a + 1, s, t, u, h => by
    have hb0 : 0 < b := by omega
    have e : t + b ^ (a + 1) * u = b * (t / b + b ^ a * u) + t % b := by
      rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b (b ^ a)]
      have := Nat.div_add_mod t b; omega
    rw [e]
    have := law s ⟨t % b, Nat.mod_lt t hb0⟩ (t / b + b ^ a * u)
    simp only at this
    rw [this, kernel_read_low_digits law a _ (t / b) u (by
      rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))]
    rfl

theorem readZeros_add : ∀ (a c : Nat) (s : Fin (m + 1)),
    readZeros hb tr s (a + c) = readZeros hb tr (readZeros hb tr s a) c
  | 0, c, s => by simp [readZeros]
  | a + 1, c, s => by
    rw [show a + 1 + c = (a + c) + 1 by omega, readZeros, readZeros, readZeros_add a c]

theorem readDigits_zero_eq_readZeros : ∀ (z : Nat) (s : Fin (m + 1)),
    readDigits hb tr s 0 z = readZeros hb tr s z
  | 0, s => rfl
  | z + 1, s => by
    simp only [readDigits, readZeros, Nat.zero_mod, Nat.zero_div]
    exact readDigits_zero_eq_readZeros z _

/-- From `m + 1` zeros on, `fact (m + 1)` more zeros change nothing. -/
theorem readZeros_add_fact (s : Fin (m + 1)) :
    ∀ z, m + 1 ≤ z → readZeros hb tr s (z + fact (m + 1)) = readZeros hb tr s z := by
  have hcoll : ∃ i j, i < j ∧ j < m + 2 ∧ readZeros hb tr s i = readZeros hb tr s j := by
    refine Classical.byContradiction fun h => ?_
    have := Rule30LeftUnbounded.pigeonhole (m + 1) (m + 2) (fun i => (readZeros hb tr s i).val)
      (fun i _ => (readZeros hb tr s i).isLt) (fun i j hi hj hf => by
        rcases Nat.lt_trichotomy i j with h1 | h1 | h1
        · exact absurd ⟨i, j, h1, hj, Fin.ext hf⟩ h
        · exact h1
        · exact absurd ⟨j, i, h1, hi, (Fin.ext hf).symm⟩ h)
    omega
  obtain ⟨i, j, hij, hj, he⟩ := hcoll
  have step : ∀ z, i ≤ z → readZeros hb tr s (z + (j - i)) = readZeros hb tr s z := by
    intro z hz
    obtain ⟨c, rfl⟩ : ∃ c, z = i + c := ⟨z - i, by omega⟩
    rw [show i + c + (j - i) = j + c by omega, readZeros_add, readZeros_add, he]
  have mul : ∀ c z, i ≤ z → readZeros hb tr s (z + c * (j - i)) = readZeros hb tr s z := by
    intro c
    induction c with
    | zero => intro z _; simp
    | succ c ih =>
      intro z hz
      rw [show z + (c + 1) * (j - i) = (z + c * (j - i)) + (j - i) by
        rw [Nat.succ_mul]; omega, step _ (by omega), ih z hz]
  intro z hz
  obtain ⟨c, hc⟩ := dvd_fact (p := j - i) (n := m + 1) (by omega) (by omega)
  rw [hc, Nat.mul_comm, mul c z (by omega)]

end Pump

/-- If `f` has a finite base-`b` kernel, there are `N` and `P > 0` such that a run of at least `N`
zero digits between the low digits `t < b ^ a` and a high part `u` can be lengthened by any
multiple of `P`. -/
theorem finite_radix_kernel_pumps_zeros {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool}
    (hf : HasFiniteRadixKernel b hb f) :
    ∃ N P, 0 < P ∧ ∀ a t z c u, t < b ^ a → N ≤ z →
      f (t + b ^ (a + z + c * P) * u) = f (t + b ^ (a + z) * u) := by
  obtain ⟨m, init, G, tr, hinit, law⟩ := hf
  refine ⟨m + 1, fact (m + 1), fact_pos _, fun a t z c u ht hz => ?_⟩
  have key : ∀ w, f (t + b ^ (a + w) * u) =
      G (readZeros hb tr (readDigits hb tr init t a) w) u := by
    intro w
    rw [← hinit, Nat.pow_add, Nat.mul_assoc, kernel_read_low_digits hb law a _ t _ ht]
    have := kernel_read_low_digits hb law w (readDigits hb tr init t a) 0 u (Nat.pow_pos (by omega))
    rw [Nat.zero_add] at this
    rw [this, readDigits_zero_eq_readZeros]
  have hc : ∀ c, readZeros hb tr (readDigits hb tr init t a) (z + c * fact (m + 1)) =
      readZeros hb tr (readDigits hb tr init t a) z := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show z + (c + 1) * fact (m + 1) = (z + c * fact (m + 1)) + fact (m + 1) by
        rw [Nat.succ_mul]; omega, readZeros_add_fact hb _ _ (by omega), ih]
  rw [show a + z + c * fact (m + 1) = a + (z + c * fact (m + 1)) by omega, key, key, hc]

/-! ### The eastern curve -/

/-- The cell `bitLen n` sites in from the right edge of row `n`. -/
def eastCurve (n : Nat) : Bool := R (bitLen n) n

theorem eastCurve_add_two_pow {k t : Nat} (hk : 3 ≤ k) (ht : t < 2 ^ k) :
    eastCurve (t + 2 ^ k) = R (k + 1) t := by
  unfold eastCurve
  rw [bitLen_add_two_pow ht]
  exact (per_upper (k + 1) (by omega)).pow_mono (by omega) t

/-- The eastern curve passes through the centre column and the cells to its right:
`eastCurve (2 ^ (ℓ - 1) + ℓ + x) = cell (ℓ + x) x`. -/
theorem eastCurve_cell {l x : Nat} (hl : 4 ≤ l) (hx : l + x < 2 ^ (l - 1)) :
    eastCurve (2 ^ (l - 1) + (l + x)) = cell (l + x) x := by
  have := eastCurve_add_two_pow (k := l - 1) (t := l + x) (by omega) hx
  rw [Nat.add_comm, this, show l - 1 + 1 = l by omega]
  unfold R; exact cell_congr (by omega)

/-- The eastern curve encodes the centre column: `eastCurve (2 ^ (ℓ - 1) + ℓ) = center ℓ`. -/
theorem eastCurve_encodes_center {l : Nat} (hl : 4 ≤ l) :
    eastCurve (2 ^ (l - 1) + l) = Rule30Prize.center l := by
  have := eastCurve_cell (x := 0) hl (by have := two_mul_le_two_pow (l - 1) (by omega); omega)
  simpa [Rule30Prize.center] using this

/-! ### Any depth -/

/-- The cell `g (bitLen n)` sites in from the right edge of row `n`. -/
def eastCurveAt (g : Nat → Nat) (n : Nat) : Bool := R (g (bitLen n)) n

/-- On an input `t + 2 ^ E * x` with `2 ^ E` above the period of the diagonal read, the curve reads
the low part `t`. -/
theorem eastCurveAt_add_two_pow_mul {g : Nat → Nat} (cap : ∀ l, g l ≤ l) {t E x : Nat}
    (lo : t < 2 ^ E) (pos : 1 ≤ x) (room : 2 * bitLen x + 1 ≤ E) :
    eastCurveAt g (t + 2 ^ E * x) = R (g (E + bitLen x)) t := by
  unfold eastCurveAt
  rw [bitLen_add_two_pow_mul lo pos]
  by_cases big : 2 ≤ g (E + bitLen x)
  · have := cap (E + bitLen x)
    have hp := ((per_upper (g (E + bitLen x)) big).pow_mono (b := E) (by omega)).mul x
    rw [Nat.mul_comm]; exact hp t
  rcases (show g (E + bitLen x) = 0 ∨ g (E + bitLen x) = 1 by omega) with hz | ho
  · rw [hz, R_zero, R_zero]
  · rw [ho, show E = E - 1 + 1 by omega, Nat.mul_comm (2 ^ (E - 1 + 1))]
    exact ((per_one (E - 1)).mul x) t

/-- Automaticity in any base bounds the depth: if `g ℓ ≤ ℓ` and the cell `g (bitLen n)` sites in
from the right edge of row `n` is `b`-automatic, then `g` is bounded. The depth need not be
monotone. -/
theorem bounded_depth_of_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (automatic : IsRadixAutomatic b hb (eastCurveAt g)) :
    ∃ C, ∀ l, g l ≤ C := by
  obtain ⟨N, P, hP, shift⟩ := finite_radix_kernel_pumps_zeros hb
    ((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases
      b hb (eastCurveAt g)).1.1 automatic)
  let B := bitLen b
  let C := (1 + N + 2 * P) * B + 1
  obtain ⟨W, large⟩ := exists_mul_add_lt_two_pow (3 * B + 1) (3 * C + 5)
  let first := fun l => (g l + 1) / 2
  have repeatEarlier (l : Nat) (size : 2 ^ W ≤ l) : ∃ l' < l, first l' = first l := by
    have pos : 1 ≤ l := Nat.le_trans (Nat.one_le_two_pow) size
    let w := bitLen l - 1
    have floor : 2 ^ w ≤ l := two_pow_bitLen_pred_le pos
    have ceiling : l < 2 ^ (w + 1) := by
      rw [show w + 1 = bitLen l by have := bitLen_pos pos; omega]
      exact lt_two_pow_bitLen l
    have ge : W ≤ w := by
      apply Nat.le_of_not_lt
      intro h
      exact Nat.not_lt_of_ge
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w + 1 ≤ W by omega)) size) ceiling
    let a := w + 1
    let x := b ^ (a + N)
    let y := b ^ (a + N + 2 * P)
    have hx : 1 ≤ x := Nat.pow_pos (by omega)
    have hy : 1 ≤ y := Nat.pow_pos (by omega)
    have hxy : 4 * x ≤ y := by
      change 4 * b ^ (a + N) ≤ b ^ (a + N + 2 * P)
      rw [Nat.pow_add b (a + N) (2 * P), Nat.mul_comm 4]
      apply Nat.mul_le_mul_left
      have h1 : 2 ^ 2 ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (2 * P) ≤ b ^ (2 * P) := Nat.pow_le_pow_left hb _
      exact Nat.le_trans h1 h2
    have growth : bitLen x + 2 ≤ bitLen y :=
      Nat.le_trans (Nat.le_of_eq (bitLen_four_mul hx).symm) (bitLen_mono hxy)
    have ysmall : bitLen y ≤ w * B + C := by
      have le := bitLen_pow_le b (a + N + 2 * P)
      rw [show a + N + 2 * P = w + (1 + N + 2 * P) by dsimp [a]; omega, Nat.add_mul] at le
      simpa [y, a, B, C, Nat.add_assoc] using le
    have plenty : 3 * bitLen y + w + 5 ≤ l := by
      have h := Nat.lt_of_lt_of_le (large w ge) floor
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
      have h' := Nat.mul_le_mul_left 3 ysmall
      rw [Nat.mul_add, Nat.mul_left_comm 3 w] at h'
      have e : 3 * B * w = w * (3 * B) := Nat.mul_comm _ _
      rw [← Nat.mul_assoc, e] at h
      omega
    let E := l - bitLen y
    have Ey : E + bitLen y = l := by dsimp [E]; omega
    have xsm : E + bitLen x < l := by omega
    let l' := E + bitLen x
    refine ⟨l', xsm, first_black_eq_of_agree ?_⟩
    intro t ht
    have top : t ≤ l := by
      have h1 := cap l'
      have h2 := cap l
      dsimp [first, l'] at *
      omega
    have ht2 : t < 2 ^ (w + 1) := Nat.lt_of_le_of_lt top ceiling
    have htE : t < 2 ^ E := Nat.lt_of_lt_of_le ht2
      (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega))
    have hta : t < b ^ a := Nat.lt_of_lt_of_le ht2 (Nat.pow_le_pow_left hb _)
    have left := eastCurveAt_add_two_pow_mul cap htE hx (by dsimp [E]; omega)
    have right := eastCurveAt_add_two_pow_mul cap htE hy (by dsimp [E]; omega)
    have h := shift a t N 2 (2 ^ E) hta (Nat.le_refl _)
    rw [Nat.mul_comm (b ^ (a + N + 2 * P)), Nat.mul_comm (b ^ (a + N)), right, left, Ey] at h
    exact h.symm
  have bound : ∀ l, first l ≤ 2 ^ W := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      by_cases size : 2 ^ W ≤ l
      · obtain ⟨l', lt, eq⟩ := repeatEarlier l size
        exact eq ▸ ih l' lt
      · have h := cap l
        dsimp [first]
        omega
  refine ⟨2 * 2 ^ W, fun l => ?_⟩
  have h := bound l
  dsimp [first] at h
  omega

/-- An unbounded depth `g ℓ ≤ ℓ` gives a curve automatic in no base. -/
theorem unbounded_depth_not_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (unbounded : ∀ C, ∃ l, C < g l) :
    ¬ IsRadixAutomatic b hb (eastCurveAt g) := by
  intro h
  obtain ⟨C, H⟩ := bounded_depth_of_automatic hb cap h
  obtain ⟨l, lt⟩ := unbounded C
  exact (Nat.not_lt_of_ge (H l)) lt

/-- The eastern curve is automatic in no base. -/
theorem not_isRadixAutomatic_eastCurve {b : Nat} (hb : 2 ≤ b) :
    ¬ IsRadixAutomatic b hb eastCurve :=
  unbounded_depth_not_automatic (g := id) hb (fun _ => Nat.le_refl _)
    (fun C => ⟨C + 1, Nat.lt_succ_self C⟩)

/-! ### Every scale, in the prize's model -/

section EveryScale

open Ruliology.CellularAutomata.Rule30Problem3 (Machine Computes Machine.init)
open Rule30Submission.Rule30CrossingSequences (crossingSeq geomSum IsDyadicFoolingSet fooling_set_crossing_lower_bound sum_crossings_le_steps sumNat NoDup noDup_filter succ_mul_long_le_sumNat)
open Rule30Submission.Rule30PeriodTwoLadder (sumBelow sumBelow_const sumBelow_comm sumBelow_le_sumBelow exists_le_of_mul_le_sumBelow)

/-- The inputs of the fooling family: `foolingInput k = k + 2 ^ (2 * k - 1)`, of bit length
`2 * k`. -/
def foolingInput (k : Nat) : Nat := k + 2 ^ (2 * k - 1)

theorem eastCurve_add_two_pow_odd {k j : Nat} (hj : 2 ≤ j) (hk : k < 2 ^ (2 * j - 1)) :
    eastCurve (k + 2 ^ (2 * j - 1)) = R (2 * j) k := by
  rw [eastCurve_add_two_pow (by omega) hk, show 2 * j - 1 + 1 = 2 * j by omega]

/-- Each input of the family reads the first black tick of its diagonal. -/
theorem eastCurve_foolingInput {k : Nat} (hk : 2 ≤ k) : eastCurve (foolingInput k) = true := by
  unfold foolingInput
  rw [eastCurve_add_two_pow_odd hk
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))]
  have := R_half (j := 2 * k) (by omega)
  rwa [show (2 * k + 1) / 2 = k by omega] at this

/-- The pairs `(k, 2 ^ (2 * k - 2 - c))` for `k = m, …, m + i - 1`: the inputs of the family split
at the cut `c`. -/
def foolingPairs (m c : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | i + 1 => (m + i, 2 ^ (2 * (m + i) - 2 - c)) :: foolingPairs m c i

theorem mem_foolingPairs {m c : Nat} : ∀ {i : Nat} {p : Nat × Nat}, p ∈ foolingPairs m c i →
    ∃ j, j < i ∧ p = (m + j, 2 ^ (2 * (m + j) - 2 - c))
  | 0, p, h => by simp [foolingPairs] at h
  | i + 1, p, h => by
    simp only [foolingPairs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_foolingPairs h; exact ⟨j, by omega, rfl⟩

theorem noDup_foolingPairs (m c : Nat) : ∀ i, NoDup (foolingPairs m c i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by
      obtain ⟨j, hj, e⟩ := mem_foolingPairs h
      have := congrArg Prod.fst e; simp at this; omega, noDup_foolingPairs m c i⟩

theorem length_foolingPairs (m c : Nat) : ∀ i, (foolingPairs m c i).length = i
  | 0 => rfl
  | i + 1 => by simp [foolingPairs, length_foolingPairs m c i]

theorem foolingPair_value {m c j : Nat} (hc : c + 2 ≤ 2 * (m + j)) :
    (m + j) + 2 ^ (c + 1) * 2 ^ (2 * (m + j) - 2 - c) = foolingInput (m + j) := by
  unfold foolingInput; rw [← Nat.pow_add]; congr 2; omega

/-- At every cut `c` with `2 * m ≤ 2 ^ (c + 1)` and `c + 2 ≤ 2 * m`, every sublist of the pairs is a
dyadic fooling set for `eastCurve`. -/
theorem isDyadicFoolingSet_foolingPairs {m c : Nat} (hm : 2 ≤ m) (hlo : 2 * m ≤ 2 ^ (c + 1))
    (hhi : c + 2 ≤ 2 * m) (q : (Nat × Nat) → Bool) :
    IsDyadicFoolingSet eastCurve c ((foolingPairs m c m).filter q) := by
  refine ⟨noDup_filter q (noDup_foolingPairs m c m), fun p hp => ?_, fun p1 p2 hp1 hp2 hne _ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp).1
    exact ⟨by omega, Nat.one_le_two_pow⟩
  · obtain ⟨j1, hj1, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp1).1
    obtain ⟨j2, hj2, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp2).1
    simp only
    rw [foolingPair_value (by omega), foolingPair_value (by omega), eastCurve_foolingInput (by omega),
      eastCurve_foolingInput (by omega)]
    have hne' : j1 ≠ j2 := fun h => hne (by rw [h])
    have e1 : m + j1 + 2 ^ (c + 1) * 2 ^ (2 * (m + j2) - 2 - c) =
        (m + j1) + 2 ^ (2 * (m + j2) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    have e2 : m + j2 + 2 ^ (c + 1) * 2 ^ (2 * (m + j1) - 2 - c) =
        (m + j2) + 2 ^ (2 * (m + j1) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    rw [e1, e2]
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · left
      rw [eastCurve_add_two_pow_odd (by omega) (Nat.lt_of_lt_of_le (show m + j1 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide
    · right
      rw [eastCurve_add_two_pow_odd (by omega) (Nat.lt_of_lt_of_le (show m + j2 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide

theorem sumNat_foolingPairs {m c : Nat} (g : Nat × Nat → Nat) : ∀ i,
    sumNat ((foolingPairs m c i).map g) = sumBelow (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - c))) i
  | 0 => rfl
  | i + 1 => by
    simp only [foolingPairs, List.map_cons, sumNat, sumBelow]
    rw [sumNat_foolingPairs g i]; omega

/-- The cuts `c₀, …, c₀ + i - 1`. -/
def consecutiveCuts (c0 : Nat) : Nat → List Int
  | 0 => []
  | i + 1 => ((c0 + i : Nat) : Int) :: consecutiveCuts c0 i

theorem mem_consecutiveCuts {c0 : Nat} : ∀ {i : Nat} {x : Int}, x ∈ consecutiveCuts c0 i →
    x < ((c0 + i : Nat) : Int)
  | 0, x, h => by simp [consecutiveCuts] at h
  | i + 1, x, h => by
    simp only [consecutiveCuts, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := mem_consecutiveCuts h; omega

theorem noDup_consecutiveCuts (c0 : Nat) : ∀ i, NoDup (consecutiveCuts c0 i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by have := mem_consecutiveCuts h; omega, noDup_consecutiveCuts c0 i⟩

theorem sumNat_consecutiveCuts (c0 : Nat) (g : Int → Nat) : ∀ i,
    sumNat ((consecutiveCuts c0 i).map g) = sumBelow (fun i' => g ((c0 + i' : Nat) : Int)) i
  | 0 => rfl
  | i + 1 => by
    simp only [consecutiveCuts, List.map_cons, sumNat, sumBelow]
    rw [sumNat_consecutiveCuts c0 g i]; omega

/-- Every machine of `Rule30Problem3` computing `eastCurve` within `T` steps takes at least
`(L + 1) * (m - 2 * geomSum (q + 1) L)` steps on one of the `m` inputs `foolingInput k`,
`m ≤ k < 2 * m`, whose bit lengths lie in `[2 * m, 4 * m)`. -/
theorem eastCurve_every_scale {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (L : Nat)
    {m : Nat} (hm : 2 ≤ m) :
    ∃ k, m ≤ k ∧ k < 2 * m ∧ (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤ T (foolingInput k) := by
  let cs : Nat → Nat → Nat := fun c n => (crossingSeq (c : Int) (T n) (M.init n)).length
  -- each cut `c = m - 1 + i` bounds the sum over the family
  have percut : ∀ i, i < m → (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤
      sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m := by
    intro i hi
    have hlo : 2 * m ≤ 2 ^ (m - 1 + i + 1) :=
      Nat.le_trans (two_mul_le_two_pow m (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : m - 1 + i + 2 ≤ 2 * m := by omega
    let g : Nat × Nat → Nat := fun p =>
      (crossingSeq ((m - 1 + i : Nat) : Int) (T (p.1 + 2 ^ (m - 1 + i + 1) * p.2))
        (M.init (p.1 + 2 ^ (m - 1 + i + 1) * p.2))).length
    have hshort := fooling_set_crossing_lower_bound hc (m - 1 + i)
      ((foolingPairs m (m - 1 + i) m).filter fun p => decide (g p ≤ L)) L
      (isDyadicFoolingSet_foolingPairs hm hlo hhi _)
      (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
    have hlong := succ_mul_long_le_sumNat g L (foolingPairs m (m - 1 + i) m)
    rw [length_foolingPairs, sumNat_foolingPairs] at hlong
    have heq : sumBelow (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - (m - 1 + i)))) m =
        sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m := by
      congr 1; funext j
      show (crossingSeq _ (T _) (M.init _)).length = (crossingSeq _ (T _) (M.init _)).length
      rw [foolingPair_value (by omega)]
    rw [heq] at hlong
    have : (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤
        (L + 1) * (m - ((foolingPairs m (m - 1 + i) m).filter fun p => decide (g p ≤ L)).length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- on each input the crossings at the `m` cuts cost at most its time
  have perinput : ∀ j, sumBelow (fun i => cs (m - 1 + i) (foolingInput (m + j))) m ≤
      T (foolingInput (m + j)) := by
    intro j
    have := (sum_crossings_le_steps (consecutiveCuts (m - 1) m) (noDup_consecutiveCuts (m - 1) m)
      (T (foolingInput (m + j))) (M.init (foolingInput (m + j))))
    rw [sumNat_consecutiveCuts] at this
    exact Nat.le_trans this.1 this.2
  have total : m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L)) ≤
      sumBelow (fun j => T (foolingInput (m + j))) m := by
    calc m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L))
        = sumBelow (fun _ => (L + 1) * (m - 2 * geomSum (M.q + 1) L)) m := (sumBelow_const _ m).symm
      _ ≤ sumBelow (fun i => sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m) m :=
          sumBelow_le_sumBelow m percut
      _ = sumBelow (fun j => sumBelow (fun i => cs (m - 1 + i) (foolingInput (m + j))) m) m :=
          sumBelow_comm (fun i j => cs (m - 1 + i) (foolingInput (m + j))) m m
      _ ≤ sumBelow (fun j => T (foolingInput (m + j))) m :=
          sumBelow_le_sumBelow m (fun j _ => perinput j)
  obtain ⟨j, hj, hT⟩ := exists_le_of_mul_le_sumBelow total (by omega)
  exact ⟨m + j, by omega, by omega, hT⟩

theorem bitLen_foolingInput {k : Nat} (hk : 1 ≤ k) : bitLen (foolingInput k) = 2 * k := by
  unfold foolingInput
  rw [bitLen_add_two_pow
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))]
  omega

/-- No machine of `Rule30Problem3` computes `eastCurve` within `C * bitLen n + C` steps. -/
theorem eastCurve_not_linear {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (C : Nat) :
    ¬ ∀ n, T n ≤ C * bitLen n + C := by
  intro hT
  generalize hG : geomSum (M.q + 1) (8 * C + 8) = G
  obtain ⟨k, hk1, hk2, hk⟩ := eastCurve_every_scale hc (8 * C + 8) (m := 4 * G + C + 2) (by omega)
  rw [hG] at hk
  have hup := hT (foolingInput k)
  rw [bitLen_foolingInput (by omega)] at hup
  generalize hX : 4 * G + C + 2 - 2 * G = X at hk
  have q1 : C * (2 * k) ≤ C * (8 * X) := Nat.mul_le_mul_left _ (by omega)
  have q2 : C * (8 * X) = 8 * (C * X) := Nat.mul_left_comm C 8 X
  have q3 : (8 * C + 8 + 1) * X = 8 * (C * X) + 9 * X := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  omega

end EveryScale

/-! ### The western curve -/

open Ruliology.CellularAutomata.Rule30LeftReset (EvPer whiteCount D_evper_pow_whiteCount)
open Ruliology.CellularAutomata.Rule30FrontLaw (frontBound D_periodic_from_frontBound D_period_from_frontBound)
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals (period_mul)

/-- The cell `bitLen n` sites in from the left edge of row `n`. -/
def westCurve (n : Nat) : Bool := D (bitLen n) n

theorem westCurve_add_two_pow {k t : Nat} (ht : t < 2 ^ k) :
    westCurve (t + 2 ^ k) = D (k + 1) (2 ^ k + t) := by
  unfold westCurve; rw [bitLen_add_two_pow ht, Nat.add_comm t]

/-- If `g` has period `L` beyond `x`, `h` has period `L'` beyond `y`, and they agree on a window of
length `L + L'`, then `h` has period `L` beyond `y`. -/
theorem period_transfer_of_window {g h : Nat → Bool} {x y L L' : Nat} (hL' : 0 < L')
    (hg : ∀ u, g (x + u + L) = g (x + u)) (hh : ∀ u, h (y + u + L') = h (y + u))
    (heq : ∀ u, u < L + L' → g (x + u) = h (y + u)) : ∀ u, h (y + u + L) = h (y + u) := by
  have hm : ∀ m v, h (y + v + L' * m) = h (y + v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [show y + v + L' * (m + 1) = y + (v + L' * m) + L' by rw [Nat.mul_succ]; omega, hh,
        show y + (v + L' * m) = y + v + L' * m by omega, ih]
  intro u
  have hu := Nat.mod_add_div u L'
  have hlt := Nat.mod_lt u hL'
  rw [show y + u + L = y + (u % L' + L) + L' * (u / L') by omega,
    show y + u = y + u % L' + L' * (u / L') by omega, hm, hm,
    ← heq _ (by omega), ← heq _ (by omega), show x + (u % L' + L) = x + u % L' + L by omega, hg]

/-- The western diagonals settle early: `frontBound (k + 1) ≤ 2 ^ k` from `k = 12`. -/
theorem frontBound_succ_le_two_pow {k : Nat} (hk : 12 ≤ k) : frontBound (k + 1) ≤ 2 ^ k := by
  have h := Rule30SettledBarrierEffective.frontBound_le_count (m := k + 1) (c := (k + 5) / 6)
    (fun i hi => by have := Rule30WhiteSpacing.whiteCount_bound i; omega)
  generalize hc : (k + 5) / 6 = c at h
  have hb := two_mul_le_two_pow (k - c) (by omega)
  have hsplit : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by rw [← Nat.pow_add]; congr 1; omega
  have hX := Nat.one_le_two_pow (n := c)
  have h1 : (k + 2) * 2 ^ c ≤ 2 ^ k := by
    rw [hsplit, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : (k + 2) * 2 ^ c = (k + 1) * 2 ^ c + 2 ^ c := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- One pumping step: a period `2 ^ e` of the western diagonal `k + 1` passes to diagonal
`k + 1 + P`. -/
theorem westCurve_period_step {N P : Nat} (hP : 0 < P) (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ s, frontBound (k + 1 + P) ≤ s → D (k + 1 + P) (s + 2 ^ e) = D (k + 1 + P) s := by
  have f1 := frontBound_succ_le_two_pow (k := k) (by omega)
  have f2 := frontBound_succ_le_two_pow (k := k + P) (by omega)
  rw [show k + P + 1 = k + 1 + P by omega] at f2
  have wc := Rule30WhiteSpacing.whiteCount_bound (k + 1 + P)
  have hL1 : 2 ^ e ≤ 2 ^ (k - N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hL2 : 2 ^ whiteCount (k + 1 + P) ≤ 2 ^ (k - N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW : 2 ^ (k - N) = 2 * 2 ^ (k - N - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, k - N = r + 1 := ⟨k - N - 1, by omega⟩
    rw [hr, show r + 1 - 1 = r by omega, Nat.pow_succ]; omega
  obtain ⟨T0, hT0⟩ := D_evper_pow_whiteCount (k + 1 + P)
  have base := D_period_from_frontBound hT0
  have tr := period_transfer_of_window (g := D (k + 1)) (h := D (k + 1 + P)) (x := 2 ^ k)
    (y := 2 ^ (k + P)) (L := 2 ^ e) (L' := 2 ^ whiteCount (k + 1 + P)) (Nat.two_pow_pos _)
    (fun u => hper _ (by omega))
    (fun u => base _ (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ k + P by omega); omega))
    (fun u hu => by
      have hu' : u < 2 ^ (k - N) := by omega
      have h := hpump (k - N) u N 1 1 hu' (Nat.le_refl _)
      rw [show k - N + N = k by omega, Nat.one_mul, Nat.mul_one, Nat.mul_one,
        westCurve_add_two_pow (Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega))),
        westCurve_add_two_pow (Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega))),
        show k + P + 1 = k + 1 + P by omega] at h
      exact h.symm)
  intro s hs
  have hj := D_periodic_from_frontBound (k + 1 + P)
  have hy : 2 ^ (k + P) ≤ s + 2 ^ (k + 1 + P) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k + P ≤ k + 1 + P by omega); omega
  rw [← hj (s + 2 ^ e) (Nat.le_trans hs (Nat.le_add_right _ _)),
    show s + 2 ^ e + 2 ^ (k + 1 + P) = s + 2 ^ (k + 1 + P) + 2 ^ e by omega]
  have := tr (s + 2 ^ (k + 1 + P) - 2 ^ (k + P))
  rw [show 2 ^ (k + P) + (s + 2 ^ (k + 1 + P) - 2 ^ (k + P)) = s + 2 ^ (k + 1 + P) by omega] at this
  rw [this, hj s hs]

theorem westCurve_period_iterate {N P : Nat} (hP : 0 < P) (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ i s, frontBound (k + 1 + i * P) ≤ s →
      D (k + 1 + i * P) (s + 2 ^ e) = D (k + 1 + i * P) s := by
  intro i
  induction i with
  | zero => simpa using hper
  | succ i ih =>
    have := westCurve_period_step hP hpump (k := k + i * P) (e := e) (by omega)
      (by have := Nat.zero_le (i * P); omega)
      (by rw [show k + i * P + 1 = k + 1 + i * P by omega]; exact ih)
    rw [show k + i * P + 1 + P = k + 1 + (i + 1) * P by rw [Nat.succ_mul]; omega] at this
    exact this

/-- The western curve is not `2`-automatic. -/
theorem not_isRadixAutomatic_westCurve : ¬ IsRadixAutomatic 2 (Nat.le_refl 2) westCurve := by
  intro hf
  obtain ⟨N, P, hP, hpump⟩ := finite_radix_kernel_pumps_zeros (Nat.le_refl 2)
    (((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases 2
      (Nat.le_refl 2) westCurve).1).1 hf)
  generalize hk : 6 * (N + P + 8) = k
  have w1 := Rule30WhiteSpacing.whiteCount_bound (k + 1)
  have w2 := Rule30WhiteSpacing.whiteCount_bound (k + 2)
  let e := max (whiteCount (k + 1)) (whiteCount (k + 2))
  have he : e ≤ (k + 7) / 6 := by simp only [e]; omega
  have up : ∀ j, whiteCount j ≤ e → ∀ s, frontBound j ≤ s → D j (s + 2 ^ e) = D j s := by
    intro j hj s hs
    obtain ⟨T0, hT0⟩ := D_evper_pow_whiteCount j
    have := period_mul (D_period_from_frontBound hT0) (2 ^ (e - whiteCount j)) s hs
    rwa [← Nat.pow_add, show e - whiteCount j + whiteCount j = e by omega] at this
  have i1 := westCurve_period_iterate hP hpump (k := k) (e := e) (by omega) (by omega)
    (up (k + 1) (Nat.le_max_left _ _))
  have i2 := westCurve_period_iterate hP hpump (k := k + 1) (e := e) (by omega) (by omega)
    (up (k + 1 + 1) (Nat.le_max_right _ _))
  have bound := Rule30LeftAntiPeriod.D_pair_period_bound (m := k + 1 + 2 ^ (2 * 2 ^ e) * P)
    (Nat.two_pow_pos e) ⟨_, i1 (2 ^ (2 * 2 ^ e))⟩
    ⟨_, by rw [show k + 1 + 2 ^ (2 * 2 ^ e) * P + 1 = k + 1 + 1 + 2 ^ (2 * 2 ^ e) * P by omega]
           exact i2 (2 ^ (2 * 2 ^ e))⟩
  have := Nat.le_mul_of_pos_right (2 ^ (2 * 2 ^ e)) hP
  omega

end Rule30LogDepthCurves

end Rule30Submission

import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30UniformEntry

/-! Permanent agreement west of a single flip, on a fixed arbitrary east,
while avoiding any prescribed countable list of initial western halves.
In the Lean coordinates the common boundary is site 0 and the flip is at 1. -/
namespace FirstArrival

open Ruliology.CellularAutomata
open Rule30Jen Rule30Ether Rule30Realization Rule30AlternatingArrivals

private theorem no_black_driver {F : Nat → Nat → Bool} {T : Nat}
    (law : IsR30 F) (alt : Alt F T)
    (black : ∀ t, T ≤ t → F (t+1) 0 = rule true (F t 0) (F t 1)) : False := by
  have quiet (m : Nat) : gate F T m = false := by
    have h := black (T+2*m+1) (by omega)
    rw [(alt m).2, show T+2*m+1+1 = T+2*(m+1) by omega, (alt (m+1)).1] at h
    change F (T+2*m+1) 1 = false
    cases e : F (T+2*m+1) 1 with
    | false => rfl
    | true => rw [e] at h; cases h
  let w := [false, false, false, false, false]
  apply Rule30UniformEntry.gate_words law alt w (by decide) 0
  intro k hk
  change gate F T (35+(0+k)) = w.getD k false
  rw [quiet]
  have bound : k < 5 := hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with h|h|h|h|h <;> subst k <;> rfl

/-- If the shared western neighbour is black whenever the two boundary cells
    differ, the boundary cells agree arbitrarily late. -/
theorem agreement_after {F H : Nat → Nat → Bool} {g : Nat → Bool} (law : IsR30 F)
    (fstep : ∀ t, F (t+1) 0 = rule (g t) (F t 0) (F t 1))
    (hstep : ∀ t, H (t+1) 0 = rule (g t) (H t 0) (H t 1))
    (mask : ∀ t, F t 0 ≠ H t 0 → g t = true) (T : Nat) :
    ∃ t, T ≤ t ∧ F t 0 = H t 0 := by
  apply Classical.byContradiction
  intro none
  have neq (t : Nat) (ht : T ≤ t) : F t 0 ≠ H t 0 := fun e => none ⟨t,ht,e⟩
  have black (t : Nat) (ht : T ≤ t) := mask t (neq t ht)
  have toggle (t : Nat) (ht : T ≤ t) : F (t+1) 0 = !(F t 0) := by
    have a := fstep t
    have b := hstep t
    have n := neq t ht
    have n' := neq (t+1) (by omega)
    rw [black t ht] at a b
    cases e : F t 0 <;> cases e' : H t 0 <;> simp_all [rule]
  obtain ⟨s,hs,one⟩ : ∃ s, T ≤ s ∧ F s 0 = true := by
    cases e : F T 0 with
    | true => exact ⟨T,Nat.le_refl _,e⟩
    | false => exact ⟨T+1,by omega,by rw [toggle T (by omega),e]; rfl⟩
  have alt : Alt F s := by
    intro k
    have first : F (s+2*k) 0 = true := by
      induction k with
      | zero => simpa using one
      | succ k ih =>
        rw [show s+2*(k+1) = s+2*k+1+1 by omega, toggle _ (by omega),
          toggle _ (by omega), ih]
        rfl
    exact ⟨first,by rw [toggle _ (by omega),first]; rfl⟩
  exact no_black_driver law alt (fun t ht => by rw [fstep,black t (by omega)])

private structure State where
  row : Bool → Int → Bool
  count : Nat

private def free (s : State) : Prop := s.row false 1 = s.row true 1
private instance (s : State) : Decidable (free s) := inferInstanceAs (Decidable (_ = _))

-- At an agreement use the next excluded trace. Otherwise black masks
-- the difference from the inverse rule which reconstructs the west.
private def guard (bad : Nat → Nat → Bool) (t : Nat) (s : State) : Bool :=
  if free s then !(bad s.count t) else true

private def run (R : Bool → Int → Bool) (bad : Nat → Nat → Bool) : Nat → State
  | 0 => ⟨R,0⟩
  | t+1 =>
    let s := run R bad t
    let g := guard bad t s
    ⟨fun b j => rule (if j = 1 then g else s.row b (j-1)) (s.row b j) (s.row b (j+1)),
      if free s then s.count+1 else s.count⟩

private theorem run_eq (R : Bool → Int → Bool) (bad : Nat → Nat → Bool)
    (t : Nat) (b : Bool) (j : Int) :
    (run R bad t).row b j = rh (R b) (fun u => guard bad u (run R bad u)) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => simp only [run, rh, ih]

/-- Build one shared driver, advancing the index of the excluded trace
    exactly when the two cells agree. Every index eventually occurs. -/
private theorem choose_guard (R : Bool → Int → Bool) (bad : Nat → Nat → Bool) :
    ∃ g : Nat → Bool,
      (∀ t, (g t || rh (R false) g t 1) = (g t || rh (R true) g t 1)) ∧
      (∀ i, ∃ t, g t ≠ bad i t) := by
  let s := run R bad
  let g := fun t => guard bad t (s t)
  let F := fun b t (j : Nat) => (s t).row b ((j:Int)+1)
  have eqfree (t : Nat) : free (s t) ↔ F false t 0 = F true t 0 := Iff.rfl
  have law : IsR30 (F false) := by
    intro t j
    simp [F,s,run,Int.add_assoc,show (j:Int)+2 ≠ 1 by omega,
      show (j:Int)+2-1 = (j:Int)+1 by omega]
  have step (b : Bool) (t : Nat) :
      F b (t+1) 0 = rule (g t) (F b t 0) (F b t 1) := by simp [F,g,s,run]
  have mask (t : Nat) (h : ¬free (s t)) : g t = true := by simp [g,guard,h]
  have inc (t : Nat) : (s (t+1)).count = if free (s t) then (s t).count+1 else (s t).count := rfl
  have mono (t d : Nat) : (s t).count ≤ (s (t+d)).count := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [Nat.add_succ,inc]
      split <;> omega
  have unbounded (i : Nat) : ∃ t, i ≤ (s t).count := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨u,hu,agree⟩ := agreement_after law (step false) (step true)
        (fun u h => mask u (fun e => h ((eqfree u).mp e))) t
      have m := mono t (u-t)
      rw [show t+(u-t) = u by omega] at m
      exact ⟨u+1,by rw [inc,ite_eq_left ((eqfree u).mpr agree)]; omega⟩
  have seen (t i : Nat) (hi : i < (s t).count) : ∃ u, g u ≠ bad i u := by
    induction t with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ t ih =>
      rw [inc] at hi
      by_cases h : free (s t)
      · rw [ite_eq_left h] at hi
        by_cases e : i = (s t).count
        · exact ⟨t,by simp [g,guard,h,e]⟩
        · exact ih (by omega)
      · exact ih (by simpa [h] using hi)
  refine ⟨g,?_,fun i => by obtain ⟨t,ht⟩ := unbounded (i+1); exact seen t i (by omega)⟩
  intro t
  change (g t || rh (R false) _ t 1) = (g t || rh (R true) _ t 1)
  rw [← run_eq R bad t false 1, ← run_eq R bad t true 1]
  by_cases h : free (s t)
  · exact congrArg (fun b => g t || b) h
  · simp [mask t h]

private theorem same_columns (A B : Int → Bool) (g : Nat → Bool)
    (h : ∀ t, (g t || rh A g t 1) = (g t || rh B g t 1)) :
    ∀ m t, lc A g m t = lc B g m t
  | 0, _ => rfl
  | 1, t => congrArg (xor (g (t+1))) (h t)
  | m+2, t => by
    simp only [lc]
    rw [same_columns A B g h (m+1) (t+1), same_columns A B g h (m+1) t,
      same_columns A B g h m t]

/-- Fix the common east of the flipped site. For any countable list of
    forbidden western halves there is a pair differing only at site 1.
    Every site at or west of 0 agrees at every tick. Its initial common
    west differs from each member of the list. -/
theorem permanently_masked (east : Nat → Bool) (excluded : Nat → Nat → Bool) :
    ∃ A B : Int → Bool, A 1 = false ∧ B 1 = true ∧
      (∀ n : Nat, A ((n:Int)+2) = east n ∧ B ((n:Int)+2) = east n) ∧
      (∀ t j, j ≤ 0 → evol A t j = evol B t j) ∧
      (∀ i, ¬∀ n : Nat, A (-(n:Int)) = excluded i n) := by
  let R := fun (b : Bool) (p : Int) => if p = 1 then b else east (p-2).toNat
  let candidate := fun i (p : Int) => if 1 ≤ p then R false p else excluded i (-p).toNat
  obtain ⟨g,mask,avoid⟩ := choose_guard R (fun i t => evol (candidate i) t 0)
  let A := conf (R false) g
  let B := conf (R true) g
  have ar := realize (R false) g
  have br := realize (R true) g
  refine ⟨A,B,(ar.1 1 (by decide)).trans (by rfl),(br.1 1 (by decide)).trans (by rfl),?_,?_,?_⟩
  · intro n
    rw [show A ((n:Int)+2) = _ from ar.1 _ (by omega),
      show B ((n:Int)+2) = _ from br.1 _ (by omega)]
    simp [R,show (n:Int)+2 ≠ 1 by omega]
  · intro t j hj
    simp only [A, B, evol_conf, ite_eq_right (show ¬1 ≤ j by omega)]
    exact same_columns _ _ g mask _ _
  · intro i allBits
    have eq : A = candidate i := by
      funext p
      by_cases hp : 1 ≤ p
      · simpa [candidate,hp] using ar.1 p hp
      · have e := allBits (-p).toNat
        rw [show -(((-p).toNat:Int)) = p by omega] at e
        simpa [candidate,hp] using e
    obtain ⟨t,ne⟩ := avoid i
    exact ne ((ar.2 t).symm.trans (congrArg (fun x => evol x t 0) eq))

-- Each eventually periodic stream admits an initial block and a repeated
-- block of the same positive width. A top sentinel bit encodes that width.
private def westGuess (v n : Nat) : Bool :=
  let w := v.log2/2
  (v-2^v.log2).testBit (if n < w then n else w+(n-w)%w)

private theorem guess_of_periodic {f : Nat → Bool} (hf : EventuallyPeriodic f) :
    ∃ v, ∀ n, f n = westGuess v n := by
  obtain ⟨T,P,hp,rep⟩ := hf
  let w := (T+1)*P
  have big : T+1 ≤ w := Nat.le_mul_of_pos_right _ hp
  have repW (n : Nat) (hn : w ≤ n) : f (n+w) = f n :=
    periodic_mul rep (T+1) n (by omega)
  let bits := code (fun _ j => f (j-1)) 0 (2*w) % 2^(2*w)
  have pos := Nat.two_pow_pos (2*w)
  have small : bits < 2^(2*w) := Nat.mod_lt _ pos
  let v := 2^(2*w)+bits
  have log : v.log2 = 2*w := by
    apply (Nat.log2_eq_iff (n:=v) (by dsimp [v]; omega)).mpr
    dsimp [v]
    rw [Nat.pow_succ]
    omega
  have readBit (j : Nat) (hj : j < 2*w) : bits.testBit j = f j := by
    simp [bits,Nat.testBit_mod_two_pow,code_bit,hj]
  refine ⟨v,fun n => ?_⟩
  simp only [westGuess,log,show 2*w/2 = w by omega,show v-2^(2*w) = bits by simp [v]]
  split
  · rename_i hn
    exact (readBit n (by omega)).symm
  · rename_i hn
    have rem := Nat.mod_lt (n-w) (show 0<w by omega)
    rw [readBit _ (by omega)]
    have div := Nat.mod_add_div (n-w) w
    have eq : w+(n-w)%w + ((n-w)/w)*w = n := by
      rw [Nat.mul_comm ((n-w)/w)]; omega
    exact (congrArg f eq).symm.trans (periodic_mul repW ((n-w)/w) (w+(n-w)%w) (by omega))

/-- On every prescribed east, the common west which never sees the flip
    can have no eventually periodic spatial tail. -/
theorem permanently_masked_aperiodic_west (east : Nat → Bool) :
    ∃ A B : Int → Bool, A 1 = false ∧ B 1 = true ∧
      (∀ n : Nat, A ((n:Int)+2) = east n ∧ B ((n:Int)+2) = east n) ∧
      (∀ t j, j ≤ 0 → evol A t j = evol B t j) ∧
      ¬ EventuallyPeriodic (fun n : Nat => A (-(n:Int))) := by
  obtain ⟨A,B,a,b,r,w,miss⟩ := permanently_masked east westGuess
  refine ⟨A,B,a,b,r,w,?_⟩
  intro h
  obtain ⟨v,hv⟩ := guess_of_periodic h
  exact miss v hv

end FirstArrival

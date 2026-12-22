module
public import Width

/-!
# Finite quiet centre prefixes beside a completely prescribed east

The kit already realizes entire columns and gives the dependence
of reconstructed site -m on the first m+1 colours. Clipping this
reconstruction gives a finite bijection. Restricting it to centre
words without 00 counts their distinct initial rows exactly.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.West
open Rule30Realization Rule30LightCone

/-- Fix the east and set the west beyond the chosen width to white. -/
def Fits (R : Int → Bool) (w : Nat) (r : Int → Bool) : Prop :=
  (∀ p, 1 ≤ p → r p = R p) ∧ (∀ p, p < -(w:Int) → r p = false)

/-- The kit's sideways reconstruction, clipped to width w. -/
def clipped (R : Int → Bool) (w : Nat) (u : Nat → Bool) (p : Int) : Bool :=
  if p < -(w:Int) then false else conf R u p

theorem clipped_fits (R : Int → Bool) (w : Nat) (u : Nat → Bool) :
    Fits R w (clipped R w u) := by
  constructor
  · intro p hp
    rw [clipped,ite_eq_right (by omega)]
    exact (realize R u).1 p hp
  · intro p hp
    exact ite_eq_left hp

theorem clipped_evol (R : Int → Bool) (w : Nat) (u : Nat → Bool) (t : Nat) (ht : t ≤ w) :
    evol (clipped R w u) t 0 = u t := by
  rw [← (realize R u).2 t]
  exact evol_window fun p hp _ => ite_eq_right (by omega)

/-- Finite form of the kit's realization theorem. Every centre prefix
has exactly one start of width at most w beside the given east. -/
theorem clipped_iff (R : Int → Bool) (w : Nat) (u : Nat → Bool) (r : Int → Bool) :
    r = clipped R w u ↔ Fits R w r ∧ ∀ t, t ≤ w → evol r t 0 = u t := by
  constructor
  · rintro rfl
    exact ⟨clipped_fits _ _ _,clipped_evol _ _ _⟩
  rintro ⟨fit,h⟩
  let a := fun t => evol r t 0
  have eq : r = conf R a :=
    unique (fun p hp => (fit.1 _ hp).trans ((realize R a).1 _ hp).symm)
      (fun t => ((realize R a).2 t).symm)
  funext p
  by_cases far : p < -(w:Int)
  · exact (fit.2 p far).trans (ite_eq_left far).symm
  rw [congrFun eq p,clipped,ite_eq_right far]
  unfold conf
  split
  · rfl
  · exact lc_congr R _ _ (fun s hs => h s (by omega))

/-- No finite-horizon strategy beats every fixed east before w+2,
even with a fixed centre colour if w is positive. -/
theorem quiet_with_east (R : Int → Bool) (w : Nat) (c : Bool)
    (hw : 0 < w ∨ c = true) :
    ∃ r, Fits R w r ∧ r 0 = c ∧ Quiet (evol r) 0 (w+1) := by
  let u := fun t : Nat => if t = 0 then c else true
  refine ⟨clipped R w u,clipped_fits _ _ _,clipped_evol R w u 0 (by omega),?_⟩
  intro k hk pair
  by_cases e : k = 0
  · subst k
    rcases hw with h | h
    · have black : evol (clipped R w u) 1 0 = true := clipped_evol _ _ u _ h
      exact Bool.noConfusion (black.symm.trans pair.2)
    · have black : evol (clipped R w u) 0 0 = c := clipped_evol _ _ u _ (by omega)
      exact Bool.noConfusion ((black.trans h).symm.trans pair.1)
  · have black := clipped_evol R w u (0+k) (by omega)
    rw [black] at pair
    simp only [u,Nat.zero_add,e,↓reduceIte] at pair
    exact Bool.noConfusion pair.1

def prepend (c : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => c
  | n+1 => a n

/-- Quiet prefixes from a fixed initial colour, continued with black after the deadline. -/
def quietStreams : Nat → Bool → List (Nat → Bool)
  | 0,c => [prepend c (fun _ => true)]
  | n+1,c => ((quietStreams n true) ++ if c then quietStreams n false else []).map (prepend c)

private theorem quietStreams_iff (n : Nat) (c : Bool) (u : Nat → Bool) :
    u ∈ quietStreams n c ↔ u 0 = c ∧
      (∀ k, k < n → ¬ (u k = false ∧ u (k+1) = false)) ∧
      (∀ k, n < k → u k = true) := by
  induction n generalizing c u with
  | zero =>
    rw [quietStreams,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ h => by omega,fun k h => by cases k <;> first | rfl | omega⟩
    · rintro ⟨h,_,tail⟩
      funext k
      cases k with
      | zero => exact h
      | succ k => exact tail _ (by omega)
  | succ n ih =>
    have step (v : Nat → Bool) :
        v ∈ (quietStreams n true ++ if c then quietStreams n false else []) ↔
        ¬ (c = false ∧ v 0 = false) ∧
        (∀ k, k < n → ¬ (v k = false ∧ v (k+1) = false)) ∧
        (∀ k, n < k → v k = true) := by
      cases c <;> cases hv : v 0 <;> simp [ih,hv]
    rw [quietStreams,List.mem_map]
    constructor
    · rintro ⟨v,m,rfl⟩
      obtain ⟨first,q,last⟩ := (step _).mp m
      refine ⟨rfl,?_,?_⟩
      · intro k hk
        cases k with
        | zero => exact first
        | succ k => exact q k (by omega)
      intro k hk
      cases k with
      | zero => omega
      | succ k => exact last k (by omega)
    · rintro ⟨head,q,last⟩
      refine ⟨fun k => u (k+1),(step _).mpr ?_,?_⟩
      · rw [←head]
        exact ⟨q 0 (by omega),fun k hk => q (k+1) (by omega),
          fun k hk => last (k+1) (by omega)⟩
      · funext k
        cases k with
        | zero => exact head.symm
        | succ k => rfl

private theorem quietStreams_nodup (n : Nat) (c : Bool) : (quietStreams n c).Nodup := by
  induction n generalizing c with
  | zero => simp [quietStreams]
  | succ n ih =>
    have both : (quietStreams n true ++ if c then quietStreams n false else []).Nodup := by
      cases c with
      | false => simpa using ih true
      | true =>
        apply List.nodup_append.mpr
        refine ⟨ih true,ih false,?_⟩
        rintro a ha b hb rfl
        exact Bool.noConfusion (((quietStreams_iff _ _ _).mp ha).1.symm.trans ((quietStreams_iff _ _ _).mp hb).1)
    rw [quietStreams,List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ both
    intro a b _ _ ne eq
    exact ne (funext fun k => congrFun eq (k+1))

/-- Fibonacci sequence with F(0) = 0 and F(1) = 1. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

private theorem quietStreams_length (n : Nat) (c : Bool) :
    (quietStreams n c).length = fib (n + if c then 2 else 1) := by
  induction n generalizing c with
  | zero => cases c <;> rfl
  | succ n ih =>
    cases c
    · simp only [quietStreams,List.length_map,List.length_append,ih]
      rfl
    · simp only [quietStreams,List.length_map,List.length_append,ih,↓reduceIte]
      rfl

/-- All and only the starts of width ≤ w at fixed east and centre that
survive through w transitions. This is a mathematical list of functions. -/
def quietStarts (R : Int → Bool) (w : Nat) (c : Bool) : List (Int → Bool) :=
  (quietStreams w c).map (clipped R w)

theorem mem_quietStarts (R : Int → Bool) (w : Nat) (c : Bool) (r : Int → Bool) :
    r ∈ quietStarts R w c ↔ Fits R w r ∧ r 0 = c ∧ Quiet (evol r) 0 w := by
  rw [quietStarts,List.mem_map]
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨start,q,_⟩ := (quietStreams_iff _ _ _).mp m
    refine ⟨clipped_fits _ _ _,(clipped_evol R w u 0 (by omega)).trans start,?_⟩
    intro k hk
    rw [Nat.zero_add,clipped_evol _ _ _ _ (by omega),clipped_evol _ _ _ _ (by omega)]
    exact q _ hk
  rintro ⟨fit,start,q⟩
  let u := fun k => if k ≤ w then evol r k 0 else true
  have pre (k : Nat) (hk : k ≤ w) : evol r k 0 = u k := (ite_eq_left hk).symm
  refine ⟨u,(quietStreams_iff _ _ _).mpr ?_,((clipped_iff R w u r).mpr ⟨fit,pre⟩).symm⟩
  refine ⟨(pre 0 (by omega)).symm.trans start,?_,?_⟩
  · intro k hk
    rw [←pre _ (by omega),←pre _ (by omega)]
    simpa using q k hk
  · intro k hk
    exact ite_eq_right (by omega)

theorem quietStarts_nodup (R : Int → Bool) (w : Nat) (c : Bool) :
    (quietStarts R w c).Nodup := by
  rw [quietStarts,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (quietStreams_nodup w c)
  intro a b ma mb ne eq
  apply ne
  funext k
  by_cases hk : k ≤ w
  · rw [←clipped_evol R w a k hk,eq,clipped_evol R w b k hk]
  · exact (((quietStreams_iff _ _ _).mp ma).2.2 _ (by omega)).trans
      (((quietStreams_iff _ _ _).mp mb).2.2 _ (by omega)).symm

theorem quietStarts_length (R : Int → Bool) (w : Nat) (c : Bool) :
    (quietStarts R w c).length = fib (w + if c then 2 else 1) := by
  rw [quietStarts,List.length_map,quietStreams_length]

end Ruliology.CellularAutomata.Rule30EventWords.West

module

public import Unfrozen

/-! Embed an expanding row into a full left half, including an arbitrary right driver. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair

open Rule30Jen Rule30Hearing Rule30GrowingRing

structure Driven (n : Nat) (s : History) (wall : Nat → Bool) : Prop where
  pos : 0 < n
  seam : ∀ t, s t (n+t) = true
  step : ∀ t j, j < n+t →
    s (t+1) j = rule (s t (j+1)) (s t j) (if j=0 then wall t else s t (j-1))

variable {n : Nat} {s : History} {wall : Nat → Bool} {p T S W : Nat} {w : Bool}

theorem black_iff : Driven n s (fun _ => true) ↔ Growth n s :=
  ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2,h.3⟩⟩

def trace (wall : Nat → Bool) (s : History) : Nat → Nat → Bool
  | 0,t => wall t
  | 1,t => tip s t
  | j+2,t => xor (trace wall s (j+1) (t+1)) (trace wall s (j+1) t || trace wall s j t)

def embed (wall : Nat → Bool) (s : History) : Space := fun t i => trace wall s (-i).toNat t

theorem side (wall : Nat → Bool) (s : History) : LeftOf 0 (embed wall s) := by
  intro t i hi
  obtain ⟨k,h⟩ : ∃ k : Nat, i = -(k:Int)-1 := ⟨(-i-1).toNat,by omega⟩
  rw [embed,embed,embed,embed,show (-i).toNat=k+1 by omega,show (-(i-1)).toNat=k+2 by omega,
      show (-(i+1)).toNat=k by omega,
      show trace wall s (k+2) t = xor (trace wall s (k+1) (t+1)) (trace wall s (k+1) t || trace wall s k t) from rfl,rule]
  simp

theorem depth (h : Driven n s wall) (j t : Nat) (hj : j ≤ n+t) :
    embed wall s t (-(j:Int)-1) = s t j := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have a := side wall s t (-(j:Int)-1) (by omega)
      rw [show -(j:Int)-1-1= -((j+1:Nat):Int)-1 by omega,ih j (by omega) t (by omega),
          ih j (by omega) (t+1) (by omega),h.step _ _ (by omega)] at a
      have r : embed wall s t (-(j:Int)-1+1) = if j=0 then wall t else s t (j-1) := by
        cases j with
        | zero => rfl
        | succ k =>
          rw [show -((k+1:Nat):Int)-1+1= -(k:Int)-1 by omega,ih k (by omega) t (by omega),
            ite_eq_right (by omega)]
          rfl
      rw [r,rule,rule] at a
      exact (congrArg (fun u => xor u (s t j || if j=0 then wall t else s t (j-1))) a.symm
        |> fun b => by simpa using b)

theorem diagonal (h : Driven n s wall) (t : Nat) (_ : 0 ≤ t) :
    embed wall s t (-(n:Int)-1-t) = true := by
  rw [show -(n:Int)-1-t= -((n+t:Nat):Int)-1 by omega,depth h _ _ (by omega),h.seam]

/-- Period bound on the last cell. The wall may start with an arbitrary transient. -/
theorem tip_min (h : Driven n s wall) (fixed : ∀ t, W ≤ t → wall t = w)
    (hp : 0 < p) (rep : ∀ t, T ≤ t → tip s (t+p) = tip s t) : 36 ≤ p := by
  apply pair_min (side wall s) w (W := W) (fun t ht => fixed t ht) (b := 0) (by omega) hp
    (S := W+T) _ _ (diagonal h)
  · intro t ht
    change wall (t+p) = wall t
    rw [fixed _ (by omega),fixed _ (by omega)]
  · exact fun t ht => rep t (by omega)

/-- The same floor at every neighbouring pair, with arbitrary incoming bits. -/
theorem depth_pair_min (h : Driven n s wall) (fixed : ∀ t, W ≤ t → wall t = w)
    (j : Nat) (hp : 0 < p) (r : ∀ t, T ≤ t → s (t+p) j = s t j)
    (r' : ∀ t, S ≤ t → s (t+p) (j+1) = s t (j+1)) : 36 ≤ p := by
  apply pair_min (side wall s) w (W := W) (fun t ht => fixed t ht)
    (b := -(j:Int)-1) (by omega) hp (S := T+S+j+1) _ _ (diagonal h)
  · intro t ht
    rw [depth h _ _ (by omega),depth h _ _ (by omega),r t (by omega)]
  · intro t ht
    rw [show -(j:Int)-1-1= -((j+1:Nat):Int)-1 by omega,depth h _ _ (by omega),
      depth h _ _ (by omega),r' t (by omega)]

theorem depth_unfrozen (h : Driven n s wall) (fixed : ∀ t, W ≤ t → wall t = w)
    (j T : Nat) (v : Bool) : ¬ ∀ t, T ≤ t → s t j = v := by
  intro frozen
  apply unfrozen (side wall s) (w := w) (W := W) (fun t ht => fixed t ht) (diagonal h)
    (b := -(j:Int)-1) (by omega) v (S := T+j)
  intro t ht
  rw [depth h _ _ (by omega),frozen t (by omega)]

theorem black_unfrozen (h : Growth n s) (j T : Nat) (v : Bool) :
    ¬ ∀ t, T ≤ t → s t j = v :=
  depth_unfrozen (black_iff.mpr h) (W := 0) (w := true) (fun _ _ => rfl) j T v

end Ruliology.CellularAutomata.Rule30ShortPair

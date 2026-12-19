module
public import EastSearch

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.EastSearch

private theorem cong (M : Nat) (C W C' W' : Nat → Bool)
    (hc : ∀ i ≤ M, C i = C' i) (hw : ∀ i < M, W i = W' i) (b : Bool) :
    possible M C W b = possible M C' W' b := by
  have e (n : Nat) (t : Nat) (ht : t ≤ M) : scan C W n t = scan C' W' n t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [scan,scan,ih (by omega),hc t (by omega),hc (t+1) (by omega),hw t (by omega)]
  simp only [possible,fun n => e n M (Nat.le_refl _)]

private def row (a b c : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => false

set_option maxHeartbeats 5000000 in
private theorem table : ∀ a b c d e f : Bool,
    let R := possible 3 (row a b c) (row d e f)
    let S := possible 2 (row b c false) (row e f false)
    (R false || R true) = true → (R false && R true) = (S false && S true) := by
  simp only [possible,Nat.any_succ,Nat.any_zero]
  decide +kernel

theorem memoryThree {x : Nat → Int → Bool} (hx : Orbit x) {v : Nat} (hv : 3 ≤ v) :
    Determined 3 x v ↔ Determined 2 x v := by
  rw [←flag_iff_determined hx,←flag_iff_determined hx]
  cases white : x v 0 with
  | true => simp [flag,white]
  | false =>
    let c := fun i => x (v-3+i) 0
    let w := fun i => x (v-3+i) (-1)
    have b3 := cong 3 c w (row (c 0) (c 1) (c 2)) (row (w 0) (w 1) (w 2))
      (by
        intro i hi
        have h : c 3=false := by unfold c; rwa [show v-3+3=v by omega]
        match i with | 0 | 1 | 2 => rfl | 3 => exact h | i+4 => omega)
      (by intro i hi; match i with | 0 | 1 | 2 => rfl | i+3 => omega)
    have b2 := cong 2 (fun i => x (v-2+i) 0) (fun i => x (v-2+i) (-1))
      (row (c 1) (c 2) false) (row (w 1) (w 2) false)
      (by
        intro i hi
        match i with
        | 0 => simp [row,c,show v-3+1=v-2 by omega]
        | 1 => simp [row,c,show v-3+2=v-2+1 by omega]
        | 2 => simp [row,show v-2+2=v by omega,white]
        | i+3 => omega)
      (by
        intro i hi
        match i with
        | 0 => simp [row,w,show v-3+1=v-2 by omega]
        | 1 => simp [row,w,show v-3+2=v-2+1 by omega]
        | i+2 => omega)
    have yes : possible 3 c w (x v 1) = true := by
      apply (possible_iff hx hv _).mpr
      refine ⟨(fun t => x (v-3+t)),fun t j => hx (v-3+t) j,⟨?_,?_⟩,?_⟩
      · intro s hs; dsimp only; rw [show v-3+(3-s)=v-s by omega]
      · intro s _ hs _; dsimp only; rw [show v-3+(3-s)=v-s by omega]
      dsimp only
      rw [show v-3+3=v by omega]
    rw [b3] at yes
    have result := table (c 0) (c 1) (c 2) (w 0) (w 1) (w 2) (by
      cases e : x v 1 <;> rw [e] at yes <;> simp [yes])
    unfold flag
    dsimp only
    rw [b3,b3,b2,b2,result,decide_eq_true hv,decide_eq_true (show 2 ≤ v by omega)]

end Ruliology.CellularAutomata.Rule30DiagonalReversal.EastSearch

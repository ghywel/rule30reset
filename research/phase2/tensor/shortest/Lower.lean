module

public import Shortest
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30GateClocks

/-!
# A checkerboard lock and a right-edge clock force the prefix lengths to diverge

One witness suffices. Left of zero the row is the checkerboard. At zero it
has Cappallo's lock with free bit zero. Site 7 is the rightmost black cell.
The moving right edge must return on every finite window. The locked front
cannot return at the same speed. The deadline bounds when the two meet.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30CheckerboardLock (cb cb_fixed LockAt Lock letter front_exact)
open Rule30GateClocks (step orbit col)
open Rule30RecordCharge (B)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

/-- The lock with free bit zero, followed by a white half-line. -/
def witness (p : Int) : Bool :=
  if p < 0 then cb p else decide (p = 0 ∨ 4 ≤ p ∧ p ≤ 7)

private theorem locked : LockAt false witness 0 := by
  have bits : ∀ k : Fin 10,
      witness (0+(k.val:Int)) = xor (cb (0+(k.val:Int))) (letter false k.val) := by
    decide +kernel
  exact ⟨rfl,fun p hp => ite_eq_left hp,fun k hk => bits ⟨k,hk⟩⟩

private theorem left (t : Nat) (p : Int) (hp : p < 0) : evol witness t p = cb p := by
  induction t generalizing p with
  | zero => exact locked.2.1 p hp
  | succ t ih =>
    rw [evol,ih _ (by omega),ih _ hp]
    by_cases he : p = -1
    · subst p; rfl
    rw [ih _ (by omega),cb_fixed]

private theorem right (t : Nat) (p : Int) (hp : (t:Int)+7 < p) :
    evol witness t p = false := by
  induction t generalizing p with
  | zero =>
    have h : 7 < p := by omega
    simp [evol,witness,show ¬p<0 by omega,show p≠0 by omega,show ¬p≤7 by omega]
  | succ t ih =>
    rw [evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

private def digits (i : Nat) := witness (7-(i:Int))

private theorem moving (t i : Nat) :
    evol witness t ((t:Int)+7-i) = orbit (fun _ b c => b || c) digits t i := by
  induction t generalizing i with
  | zero => simp [evol,digits,orbit]
  | succ t ih =>
    rw [evol,orbit,show ((t+1:Nat):Int)+7-i-1=(t:Int)+7-i by omega,ih]
    match i with
    | 0 => rw [right t _ (by omega),right t _ (by omega)]; rfl
    | 1 =>
      rw [right t (((t+1:Nat):Int)+7-↑(1:Nat)+1) (by omega),
        show ((t+1:Nat):Int)+7-↑(1:Nat)=(t:Int)+7-↑(0:Nat) by omega,ih]
      rfl
    | i+2 =>
      rw [show ((t+1:Nat):Int)+7-↑(i+2:Nat)+1=(t:Int)+7-i by omega,
        show ((t+1:Nat):Int)+7-↑(i+2:Nat)=(t:Int)+7-↑(i+1:Nat) by omega,ih,ih]
      rfl

/-- The clock returns the row from t+8−n eastwards, shifted by t. -/
private theorem returned (n t : Nat) (ht : t = 2 ^ B n) (p : Int) (lo : (t:Int)+8-n ≤ p) :
    evol witness t p = witness (p-t) := by
  by_cases far : (t:Int)+7 < p
  · rw [right _ _ far]
    exact (right 0 _ (by omega : (0:Nat)+(7:Int)<p-t)).symm
  let i := ((t:Int)+7-p).toNat
  have a : (t:Int)+7-i=p := by unfold i; omega
  have b : 7-(i:Int)=p-t := by omega
  have clock := (Rule30GateClocks.prefixExp_le_B (fun _ b c => b || c) digits n).2
    (i+1) (by unfold i; omega) 0
  rw [Nat.zero_add,← ht] at clock
  have ret := (moving t i).trans clock
  rw [a] at ret
  rw [← b]
  exact ret

/-- If the black half-line has built m pairs, the row is clean through 2m−1. -/
private theorem built (m t : Nat) (h : Wall m t) (p : Int) (hp : p < 2*(m:Int)) :
    evol witness t p = cb p := by
  by_cases hl : p < 0
  · exact left t p hl
  let y := fun i : Int => witness (i+(-1))
  have shift := evol_shift_all (x:=y) (x':=witness) (d:=-1) (fun _ => rfl)
  have dark : Black y t := by
    intro s _
    rw [← shift, left _ _ (by omega)]
    decide
  have pair := h y dark (p.toNat/2+1) (by omega) (by omega)
  rw [← shift,← shift] at pair
  by_cases even : p%2=0
  · rw [show 0+2*↑(p.toNat/2+1:Nat)-1+(-1:Int)=p by omega] at pair
    rw [pair.1]; simp [cb,show p%2 ≠ 1 by omega]
  · rw [show 0+2*↑(p.toNat/2+1:Nat)+(-1:Int)=p by omega] at pair
    rw [pair.2]; simp [cb,show p%2 = 1 by omega]

private theorem clock_size (n t : Nat) (h : t = 2 ^ B (n+7)) :
    n+7 ≤ t ∧ (t:Int)%2 = 0 := by
  have grow : ∀ a : Nat, 2*a ≤ 2^a := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      rw [Nat.pow_succ]
      by_cases ha : a=0
      · subst a; decide
      omega
  have low : n+7 ≤ 2*B (n+7) := by unfold B; omega
  have bound := grow (B (n+7))
  have even : 2 ∣ t := by
    rw [h]
    rw [show B (n+7) = (B (n+7)-1)+1 by omega,Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  omega

private theorem shifted {t : Nat} (pos : 0<t) (even : (t:Int)%2=0)
    (row : ∀ p : Int, evol witness t p = witness (p-t)) : False := by
  have lock : Lock (evol witness t) t := by
    refine ⟨false,even,?_,?_⟩
    · intro p hp
      rw [row,locked.2.1 _ (by omega : p-(t:Int)<0)]
      unfold cb
      rw [show (p-t)%2=p%2 by omega]
    · intro k hk
      rw [row,show (t:Int)+↑k-t=0+↑k by omega,locked.2.2 k hk]
      unfold cb
      rw [show ((t:Int)+↑k)%2=(0+(k:Int))%2 by omega]
  have no := (front_exact _ _ _ lock).2
  rw [locked.2.1 _ (by omega : (t:Int)-4*t < 0)] at no
  simp at no

/-- If m pairs were ready at a clock return t with 2m ≥ t+8−n,
the lock would have travelled right by t instead of 4t. -/
private theorem collision {m n t : Nat} (per : t = 2 ^ B n) (pos : 0 < t) (length : 8 ≤ n)
    (even : (t:Int)%2 = 0) (meet : (t:Int)+8-n ≤ 2*(m:Int))
    (wall : Wall m t) : False := by
  have row (p : Int) : evol witness t p = witness (p-t) := by
    by_cases lo : (t:Int)+8-n ≤ p
    · exact returned n t per p lo
    rw [built m t wall p (by omega),locked.2.1 _ (by omega : p-(t:Int)<0)]
    unfold cb
    rw [show (p-t)%2=p%2 by omega]
  exact shifted pos even row

/-- A logarithmic lower bound on every sufficient black prefix. -/
theorem period_barrier {K j : Nat} (h : Determines K j) :
    K + 2*((j-1)/2) < 2 ^ B (K+7) := by
  let t := 2 ^ B (K+7)
  obtain ⟨size,even⟩ := clock_size K t rfl
  by_cases b : t ≤ K + 2*((j-1)/2)
  · let r := (t-K)/2
    have ready := (need h).2 r (by unfold r; omega) (by unfold r; omega)
    have hk := (need h).1 (by omega)
    exact False.elim (collision (t:=t) (n:=K+7) (m:=r+1) rfl (by omega) (by omega) even
      (by unfold r; omega) (wall_later ready (by unfold r; omega)))
  · exact Nat.lt_of_not_ge b

/-- Every fixed prefix length eventually fails for all larger radii. -/
theorem unbounded (K : Nat) : ∃ J, ∀ j ≥ J, K < shortest j := by
  refine ⟨2 ^ B (K+7) + 2,fun j hj => ?_⟩
  by_cases h : shortest j ≤ K
  · have a := period_barrier ((sharp_east K j).mpr h)
    omega
  · omega

/-- The right white tail lets us recover the preceding rows from east to west. -/
private theorem cancel (s u : Nat)
    (eq : ∀ p : Int, evol witness (s+u) (p+u) = evol witness s p) :
    ∀ p : Int, evol witness u (p+u) = witness p := by
  induction s with
  | zero => rw [Nat.zero_add] at eq; exact eq
  | succ s ih =>
    apply ih
    rw [show s+1+u=s+u+1 by omega] at eq
    suffices down : ∀ n : Nat, ∀ p : Int, (s:Int)+8-n ≤ p →
        evol witness (s+u) (p+u)=evol witness s p from
      fun p => down (((s:Int)+8-p).toNat) p (by omega)
    intro n
    induction n with
    | zero => intro p lo; rw [right _ _ (by omega),right _ _ (by omega)]
    | succ n prev =>
      intro p lo
      have a := eq (p+1)
      rw [evol,evol,show p+1+u-1=p+u by omega,show p+1-1=p by omega,
        show p+1+u+1=p+1+1+u by omega,prev (p+1) (by omega),prev (p+1+1) (by omega)] at a
      exact Bool.xor_left_inj.mp a

private theorem edge_agree (d s t : Nat) (same : s % (2^B (d+8)) = t % (2^B (d+8)))
    (i : Nat) (hi : i<d+8) :
    evol witness t ((t:Int)+7-i) = evol witness s ((s:Int)+7-i) := by
  rw [moving,moving]
  let f := fun n => col (fun _ b c => b || c) digits (i+1) n
  let P := 2^B (d+8)
  have per (n : Nat) : f (n+P)=f n :=
    (Rule30GateClocks.prefixExp_le_B (fun _ b c => b || c) digits (d+8)).2 (i+1) (by omega) n
  have reduce (n : Nat) : f n = f (n % P) := by
    have a (m : Nat) : f (n%P + P*m)= f (n%P) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
    simpa only [Nat.mod_add_div] using a (n/P)
  change f t=f s
  rw [reduce t,reduce s]
  exact congrArg f same.symm

/-- On this fixed initial row the checkerboard reaches through 2k−1 by tick 2k+d. -/
def Clear (d k : Nat) : Prop :=
  ∀ p : Int, p<2*(k:Int) → evol witness (2*k+d) p = cb p

/-- No two successful ticks have the same finite right-edge clock phase. -/
theorem clear_residue {d k l : Nat} (a : Clear d k) (b : Clear d l) (lt : k<l)
    (same : (2*k+d)%(2^B (d+8))=(2*l+d)%(2^B (d+8))) : False := by
  let u := 2*(l-k)
  have sh : 2*k+d+u=2*l+d := by unfold u; omega
  have e : (u:Int)%2=0 := by unfold u; omega
  have row (p : Int) : evol witness (2*k+d+u) (p+u) = evol witness (2*k+d) p := by
    rw [sh]
    by_cases small : p<2*(k:Int)
    · rw [a _ small,b _ (by omega)]
      unfold cb
      rw [show (p+u)%2=p%2 by omega]
    by_cases far : ((2*k+d:Nat):Int)+7<p
    · rw [right _ _ (by omega), right _ _ (by omega)]
    let i := (((2*k+d:Nat):Int)+7-p).toNat
    have z := edge_agree d (2*k+d) (2*l+d) same i (by unfold i; omega)
    rwa [show ((2*l+d:Nat):Int)+7-i=p+u by unfold i; omega,
      show ((2*k+d:Nat):Int)+7-i=p by unfold i; omega] at z
  apply shifted (t:=u) (by unfold u; omega) e
  intro p
  simpa using cancel (2*k+d) u row (p-u)

/-- Every fixed allowance fails on this single row for all sufficiently large k. -/
theorem eventually_unclear (d : Nat) : ∃ N, ∀ k ≥ N, ¬ Clear d k := by
  let P := 2 ^ B (d+8)
  let f := fun k : Nat => (2*k+d)%P
  have bound : ∀ n : Nat, ∃ N, ∀ k ≥ N, f k < n → ¬Clear d k := by
    intro n
    induction n with
    | zero => exact ⟨0,fun _ _ a => by omega⟩
    | succ n ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases h : ∃ m, f m=n ∧ Clear d m
      · obtain ⟨m,hm,hc⟩ := h
        refine ⟨N+m+1,?_⟩
        intro k hk hl clean
        by_cases small : f k<n
        · exact hN k (by omega) small clean
        exact clear_residue hc clean (by omega) (show f m=f k by omega)
      · refine ⟨N,?_⟩
        intro k hk hl clean
        by_cases small : f k<n
        · exact hN k hk small clean
        exact h ⟨k,by omega,clean⟩
  obtain ⟨N,hN⟩ := bound P
  have pos : 0 < P := Nat.pow_pos (by decide)
  exact ⟨N,fun k hk => hN k hk (Nat.mod_lt _ pos)⟩

/-- The excess over 2k tends to infinity even before taking running maxima. -/
theorem excess_unbounded (d : Nat) : ∃ N, ∀ k ≥ N, 2*k+d < H k := by
  obtain ⟨N,hN⟩ := eventually_unclear d
  exact ⟨N,fun k hk => Nat.lt_of_not_ge (fun h => hN k hk (built k _ ((H_le_iff _ _).mp h)))⟩

end Ruliology.CellularAutomata.Rule30SharpPrefix

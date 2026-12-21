module

public import Shortest

/-!
# Moving and simultaneous costs

The minimum simultaneous time is subadditive and serves as a Builds
function in the sense of the kit's pulse relay module. Every bound for
the black wall therefore transfers to forcing words.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)
open Rule30PulseRelay (Builds)
open Rule30PulseRelay.EchoGeometry (WBAt)

/-- A wall at the origin suffices at every site and starting time. -/
theorem builds_iff (f : Nat → Nat) : Builds f ↔ ∀ k, H k ≤ f k := by
  constructor
  · intro b k
    apply (H_le_iff _ _).mpr
    intro x hx
    have a := b x 0 k 0 (by simpa [Black] using hx)
    simpa using a
  · intro h x m k s black i lo hi
    let y := fun p => evol x s (p+m)
    have a (u : Nat) (p : Int) : evol y u p = evol x (s+u) (p+m) :=
      (evol_shift_all (x:=y) (x':=evol x s) (d:=m) (fun _ => rfl) u p).symm.trans
        (evol_restart x s u _)
    have d : Black y (f k) := by
      intro u hu
      rw [a,Int.zero_add]
      exact black u hu
    have b := (H_le_iff k _).mp (h k) y d i lo hi
    rw [a,a,show 0+2*(i:Int)-1+m = m+2*i-1 by omega,show 0+2*(i:Int)+m = m+2*i by omega] at b
    exact b

theorem builds_H : Builds H := (builds_iff _).mpr fun _ => Nat.le_refl _

theorem H_add (a b : Nat) : H (a+b) ≤ H a + H b := by
  apply (H_le_iff _ _).mpr
  intro x dark i lo hi
  have early (t : Nat) (l : H a ≤ t) (u : t ≤ H a + H b) : WBAt x t 0 a :=
    (H_le_iff a _).mp l x (fun s hs => dark s (by omega))
  by_cases small : i ≤ a
  · exact early _ (by omega) (by omega) i lo small
  have run : ∀ s, s < H b → evol x (H a+s) (2*a) = true := by
    intro s hs
    by_cases z : a = 0
    · subst a; exact dark _ (by omega)
    have e := (early (H a+s) (by omega) (by omega) a (by omega) (by omega)).2
    rwa [Int.zero_add] at e
  have p := builds_H x _ _ _ run (i-a) (by omega) (by omega)
  rwa [show 2*(a:Int)+2*((i-a:Nat):Int)=0+2*i by omega] at p

theorem H_lower (k : Nat) : 2*k ≤ H k := by
  let x := conf (fun _ => false) (fun _ => true)
  have hx : Black x (H k) := fun i _ => (realize _ _).2 i
  have empty : ∀ (t : Nat) (p : Int), (t:Int) < p → evol x t p = false := by
    intro t
    induction t with
    | zero =>
      intro p hp
      exact (realize _ _).1 p (by omega)
    | succ t ih =>
      intro p hp
      rw [evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  by_cases h : H k < 2*k
  · have u := ((H_le_iff k _).mp (Nat.le_refl _) x hx k (by omega) (by omega)).2
    rw [empty _ _ (by omega)] at u
    contradiction
  omega

theorem last_deadline {m : Nat} (hm : 2 ≤ m) : H m ≤ cost m + 2*(m-1) := by
  have h := ((cost_iff m _).mp (Nat.le_refl _)).2 (m-1) (by omega) (by omega)
  rw [show m-1+1=m by omega] at h
  exact (H_le_iff _ _).mpr h

/-- Transfer of the rate in Wade's Rule30WallPotential.Refined.builds.
The bound is a hypothesis here so this module needs no unmerged wall code. -/
theorem refined (b : Builds (fun k => (108*k+61)/13)) (m : Nat) :
    cost m ≤ (82*m+87)/13 := by
  apply (cost_iff _ _).mpr
  refine ⟨fun _ => by omega,?_⟩
  intro r lo hi
  apply (H_le_iff _ _).mp
  have u := (builds_iff _).mp b (r+1)
  omega

theorem linear (m : Nat) : cost m ≤ 7*m+2 := by
  apply (cost_iff _ _).mpr
  refine ⟨fun _ => by omega,?_⟩
  intro r lo hi
  exact wall_later (nine _) (by omega)

/-- Repeated blocks of size q and a remainder smaller than q. -/
theorem blocks (q m : Nat) (pos : 0 < q) :
    q * H m ≤ H q * m + q*(9*q) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m < q
    · have le : H m ≤ 9*q := Nat.le_trans ((H_le_iff m _).mpr (nine m)) (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left q le) (Nat.le_add_left _ _)
    have a := ih (m-q) (by omega)
    have b := Nat.mul_le_mul_left q (H_add q (m-q))
    rw [Nat.add_sub_of_le (by omega : q ≤ m),Nat.mul_add,Nat.mul_comm q (H q)] at b
    have e : H q * m = H q * q + H q * (m-q) := by
      rw [← Nat.mul_add,Nat.add_sub_of_le (by omega : q ≤ m)]
    omega

/-- The running maximum has the same limiting cost per pair as H minus two. -/
theorem cost_blocks (q m : Nat) (pos : 0 < q) :
    q*cost m + 2*q*m ≤ H q * m + q*(9*q)+2*q := by
  have lo := H_lower q
  induction m with
  | zero => simp [cost]
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      have a := Nat.mul_le_mul_left q (show 9 ≤ 9*q by omega)
      simp only [cost]
      omega
    have le : q*cost n + 2*q*(n+1) ≤ H q * (n+1) + q*(9*q)+2*q := by
      rw [Nat.mul_succ,Nat.mul_succ (H q)]
      omega
    have step : cost (n+1) = max (cost n) (H (n+1) - 2*n) := by
      cases n with
      | zero => contradiction
      | succ _ => rfl
    rw [step]
    by_cases win : H (n+1) - 2*n ≤ cost n
    · rwa [Nat.max_eq_left win]
    rw [Nat.max_eq_right (by omega : cost n ≤ H (n+1) - 2*n),Nat.mul_sub,
      ← Nat.mul_assoc q 2 n,Nat.mul_comm q 2,Nat.mul_succ (2*q)]
    have b := blocks q (n+1) pos
    have c := Nat.mul_le_mul_right (n+1) lo
    rw [Nat.mul_succ (2*q)] at c
    omega

end Ruliology.CellularAutomata.Rule30SharpPrefix

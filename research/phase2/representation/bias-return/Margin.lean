import East
import Ruliology.CellularAutomata.Rule30PeriodTwo
import Bias
import Ruliology.CellularAutomata.Rule30LateObservation

/-! A singleton-specific margin at the endpoints of the ordinary-digit test.
    Each doubling of sufficiently large sample ages costs at least one unit
    of the integer budget 2N − 5·(number of ones in the oriented reading). -/

namespace OrdinaryMargin
open Ruliology.CellularAutomata Rule30Jen Rule30Ether
open Rule30AlternatingArrivals Rule30LateObservation OnePhase SecondReading

def ones : Nat → Nat
  | 0 => 0
  | n+1 => ones n + (binaryDigit 0 n).toNat

def pref (T : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref T n + bitAt T n

theorem orient (T n : Nat) : ones n ≤ n ∧
    pref T n = if T%2 = 0 then ones n else n-ones n := by
  induction n with
  | zero => simp [pref,ones]
  | succ n ih =>
    rw [pref,ones,ih.2]
    cases x : binaryDigit 0 n <;> rcases Nat.mod_two_eq_zero_or_one T with h|h <;>
      simp [bitAt,x,h] <;> omega

theorem mono (T : Nat) : ∀ {a b : Nat}, a ≤ b → pref T a ≤ pref T b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pref]; omega

def B (T k : Nat) := pref T (W T k)
def P (T k : Nat) := B T k + B T (k+1) + B T (k+2) + B T (k+3) + B T (k+4)

theorem bstep (T k : Nat) : B T (k+1) = B T k + hits T k := by
  unfold B hits
  rw [show W T (k+1)=W T k+2 by unfold W; omega, pref,pref,Nat.add_assoc]

theorem step {T k : Nat} (h : AltCenter T) (a : 35 ≤ k) :
    P T (k+1) ≤ P T k + 4 := by
  have q := five h k a
  have e (i) : B T (k+i+1) = B T (k+i) + hits T (k+i) := bstep T _
  have e0 := bstep T k
  have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  unfold P
  simp only [Nat.add_assoc,Nat.reduceAdd] at e1 e2 e3 e4 ⊢
  omega

theorem bound {T : Nat} (h : AltCenter T) {a b : Nat} (ha : 35 ≤ a) (hab : a ≤ b) :
    P T b + 4*a ≤ P T a + 4*b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step i hi ih =>
    have := step h (Nat.le_trans ha hi)
    change P T (i+1) + 4*a ≤ P T a + 4*(i+1)
    omega

abbrev g (T k : Nat) := gate trueRight T k

theorem tight {T k : Nat} (h : AltCenter T) (a : 35 ≤ k)
    (e : P T (k+1) = P T k + 4) :
    (g T k).toNat + (g T (k+1)).toNat + (g T (k+2)).toNat +
      (g T (k+3)).toNat + (g T (k+4)).toNat = 1 := by
  have c (i) (hi : k ≤ i) : B T (i+1) + (g T i).toNat = B T i + 1 := by
    rw [bstep,Nat.add_assoc,split_pair h i (by omega)]
  have e0 := c k (by omega); have e1 := c (k+1) (by omega); have e2 := c (k+2) (by omega)
  have e3 := c (k+3) (by omega); have e4 := c (k+4) (by omega)
  unfold P at e
  simp only [Nat.add_assoc,Nat.reduceAdd] at e1 e2 e3 e4 e
  omega

private theorem locate : ∀ a b c d e : Bool, a.toNat + b.toNat + c.toNat + d.toNat + e.toNat = 1 →
    ∃ r : Fin 5, ∀ j : Fin 5, [a,b,c,d,e].getD j.val false = decide (j.val = r.val) := by
  decide +kernel

/-- Saturation over a block fixes the entire observed gate pattern there. -/
theorem locked {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k)
    (eq : P T (2*k) = P T k + 4*k) :
    ∃ r : Fin 5, ∀ j, j < k → g T (k+j) = decide (j%5=r.val) := by
  have sat (i : Nat) (lo : k ≤ i) (hi : i < 2*k) :=
    tight h (k:=i) (by omega) (by
      have a := bound h hk lo
      have b := bound h (a:=i+1) (b:=2*k) (by omega) (by omega)
      have c := step h (k:=i) (by omega)
      omega)
  obtain ⟨r,hr⟩ := locate _ _ _ _ _ (sat k (by omega) (by omega))
  have shift (i : Nat) (lo : k ≤ i) (hi : i+1 < 2*k) :
      g T (i+5) = g T i := by
    have a := sat i lo (by omega)
    have b := sat (i+1) (by omega) hi
    simp only [Nat.add_assoc,Nat.reduceAdd] at b
    have d : (g T (i+5)).toNat = (g T i).toNat := by omega
    cases f : g T (i+5) <;> cases l : g T i <;> simp [f,l] at d ⊢
  refine ⟨r,?_⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases sm : j < 5
    · specialize hr ⟨j,sm⟩
      rw [Nat.mod_eq_of_lt sm]
      have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> exact hr
    · have d := ih (j-5) (by omega) (by omega)
      have u := shift (k+(j-5)) (by omega) (by omega)
      rw [show k+(j-5)+5=k+j by omega] at u
      rw [u,d,show (j-5)%5=j%5 by omega]

/-- Lowry's bound prevents a full doubling with no loss on this seed. -/
theorem drop {T k : Nat} (h : AltCenter T) (hk : 2*T+160 ≤ k) :
    P T (2*k) + 1 ≤ P T k + 4*k := by
  have weak := bound h (a:=k) (b:=2*k) (by omega) (by omega)
  apply Classical.byContradiction
  intro fail
  obtain ⟨r,hr⟩ := locked h (k:=k) (by omega) (by omega)
  let phase := 12 - 2*r.val
  apply all_phases phase (W T k) (2*k) (by unfold W; omega) (by unfold W; omega)
  constructor
  · intro i _
    rcases Nat.mod_two_eq_zero_or_one i with hi|hi
    · rw [show W T k+i=T+2*(k+i/2)+1 by unfold W; omega, (h _).2]
      exact (decide_eq_false (by unfold phase; omega)).symm
    · rw [show W T k+i=T+2*(k+i/2+1) by unfold W; omega, (h _).1]
      exact (decide_eq_true (by unfold phase; omega)).symm
  · intro i hi hp
    have even : i%2=0 := by unfold phase at hp; omega
    have e := hr (i/2) (by omega)
    rw [show W T k+i = T+2*(k+i/2)+1 by unfold W; omega]
    change g T (k+i/2) = _
    rw [e]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold phase
    omega

def start (T : Nat) := 2*T+160
def level (T : Nat) : Nat → Nat
  | 0 => start T
  | d+1 => 2*level T d

theorem big (T d : Nat) : start T ≤ level T d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [level]; omega

theorem gain {T : Nat} (h : AltCenter T) (d : Nat) :
    P T (level T d) + d + 4*start T ≤ P T (start T) + 4*level T d := by
  induction d with
  | zero => simp only [level, Nat.add_zero, Nat.le_refl]
  | succ d ih =>
    have := drop h (k:=level T d) (big T d)
    rw [level]
    omega

/-- The cost is cumulative and persists between doublings. -/
theorem margin {T : Nat} (h : AltCenter T) (d N : Nat) (large : W T (level T d) ≤ N) :
    5*pref T N + d + 4*start T ≤ 2*N + P T (start T) := by
  let k := (N-T)/2
  have a : level T d ≤ k := by unfold W at large; unfold k; omega
  have b := big T d
  have c := bound h (a:=level T d) (b:=k) (by unfold start at b; omega) a
  have f := gain h d
  have low (j : Nat) (hj : k ≤ j) : pref T N ≤ B T j := by
    apply mono
    unfold W at large ⊢
    unfold k at hj
    omega
  have count : 5*pref T N ≤ P T k := by
    have a0 := low k (by omega)
    have a1 := low (k+1) (by omega)
    have a2 := low (k+2) (by omega)
    have a3 := low (k+3) (by omega)
    have a4 := low (k+4) (by omega)
    unfold P
    omega
  have : 4*k ≤ 2*N := by unfold k; omega
  omega

/-- Even bounded distance outside the closed interval suffices, infinitely often. -/
theorem returns (slack : Nat)
    (often : ∀ cutoff, ∃ N, cutoff ≤ N ∧ 2*N ≤ 5*ones N+slack ∧ 5*ones N ≤ 3*N+slack) :
    ¬ ∃ T, ∀ t, T ≤ t → cell (t+2) 0 = cell t 0 := by
  rintro ⟨s,hs⟩
  obtain ⟨T,h⟩ := Rule30PeriodTwo.normalize (T0:=s) hs
  let d := P T (start T) + slack + 1
  obtain ⟨N,large,l,u⟩ := often (W T (level T d))
  have m := margin (T:=T) h d N large
  have o := orient T N
  unfold d at m
  split at o <;> omega

theorem same (n : Nat) : East.ones n = (ones n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold East.ones at *
    rw [East.total,ones,ih]
    cases binaryDigit 0 n <;> simp [bit]

open East in
/-- A sufficient condition stated solely in terms of the two eastern columns. -/
theorem eastern (sharp : Bool)
    (often : ∀ cutoff : Nat, ∃ n : Nat, cutoff ≤ n ∧
        -(n : Int) ≤ 5 * (2 * total kick (2*n) + total (low sharp) (2*n) + bit (y (2*n))) ∧
        5 * (2 * total kick (2*n) + total (high sharp) (2*n) + bit (y (2*n))) ≤ (n : Int)) :
    ¬ ∃ T, ∀ t, T ≤ t → cell (t+2) 0 = cell t 0 := by
  apply returns 0
  intro cutoff
  obtain ⟨n,hn,l,u⟩ := often cutoff
  have h := interior sharp n 0 (by omega) (by omega)
  rw [same] at h
  exact ⟨2*n,by omega,by omega,by omega⟩

end OrdinaryMargin

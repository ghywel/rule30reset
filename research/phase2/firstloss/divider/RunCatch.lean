module
public import RunTable

/-! An exact classification on the local model, then its one-way strip consequence. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30FirstLossBounds Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30ZeroBoundaryLanes (testBit_pack)
open Rule30RootedWhiteReturns (Column)
set_option autoImplicit false
variable {k : Nat} {c : Bool} {x y z : Bits}

theorem ok_end (hk : 2 ≤ k) (u : atEnd c k (win x 4 0) = true) :
    Live (pad c x k) (k+4) := by
  have bit (i : Nat) (hi : i ≤ 8) :
      (backVecPair (fill c k (win x 4 0)) (2*k+i)).1.testBit 0 = tail c x k i := by
    rw [←win_pad]
    exact (backVecPair_spec (pad c x k) (k+3) 0 (2*k+i)).1 _ (by omega)
  apply (live_tail c x hk _).mpr
  rintro j l le ⟨hl,a,b,d⟩
  simp only [atEnd,List.all_eq_true,Bool.not_eq_true',List.mem_range] at u
  have bad := Bool.eq_false_iff.mp (u j (by omega) l (by simp; omega))
  simp only [Ne,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,List.mem_range] at bad
  exact bad ⟨⟨⟨by omega,(bit _ (by omega)).trans a⟩,fun i hi =>
    (bit _ (by omega)).trans (b i hi)⟩,(bit _ (by omega)).trans d⟩

private theorem mix (p : Same (pulse x y) z 4) :
    win x 4 0 ^^^ win z 4 0 = win y 4 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,win,win,win,testBit_pack,testBit_pack,testBit_pack]
  by_cases lo : i < 4
  · simp [lo,←p _ lo,pulse]
  · simp [lo]

private theorem back (m : Nat) (hm : m < 2^4) : win m.testBit 4 0 = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  exact (show (win m.testBit 4 0).testBit j = (m % 2^4).testBit j by
    rw [win,testBit_pack,Nat.testBit_mod_two_pow,Nat.zero_add]).trans (by rw [Nat.mod_eq_of_lt hm])

theorem exact_block (hk : 2 ≤ k) (z : Bits) :
    Admits (pad true z k) (k+4) ↔ block k (win z 4 0) = false := by
  rw [admits_pad z hk]
  constructor
  · have contradicts (u v : Bits) (a : Live (pad false u k) (k+4))
        (b : Live (pad true v k) (k+4)) (p : Same (pulse u v) z 4) :
        block k (win z 4 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have r := List.all_eq_true.mp h _ (List.mem_range.mpr (win_lt u 4 0))
      simp [mix p,end_ok hk a,end_ok hk b] at r
    rintro ⟨c,u,v,a,b,p⟩
    cases c with
    | false => exact contradicts u v a b p
    | true =>
      exact contradicts v u b a (fun i h => (Bool.xor_comm _ _).trans (p _ h))
  · intro h
    have ne := Bool.eq_false_iff.mp h
    simp only [Ne,block,List.all_eq_true,Bool.not_eq_true',List.mem_range] at ne
    apply Classical.byContradiction
    intro bad
    apply ne
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp a
    have le : i < 2^4 := hi
    have r := Nat.xor_lt_two_pow le (win_lt z 4 0)
    refine bad ⟨false,i.testBit,(i ^^^ win z 4 0).testBit,ok_end hk ?_,ok_end hk ?_,?_⟩
    · rw [back _ le]; exact left
    · rw [back _ r]; exact right
    · intro j hj
      simp [pulse,Nat.testBit_xor,win,testBit_pack,hj]

theorem short_exact (hk : 2 ≤ k) (hi : k < 34) (hz : z 0 = false) :
    Admits (pad true z k) (k+4) ↔ listed k (win z 4 0) = false := by
  rw [exact_block hk]
  let m := win z 4 0
  have hm : m < 16 := win_lt z 4 0
  have he : m%2 = 0 := by
    have bit : m.testBit 0 = false := by rw [show m = win z 4 0 from rfl,win,testBit_pack]; simp [hz]
    simp [Nat.testBit_zero] at bit
    omega
  have h := List.all_eq_true.mp table (k-2) (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp h (m/2) (List.mem_range.mpr (by omega))
  have r := eq_of_beq t
  rw [show k-2+2=k by omega,show 2*(m/2)=m by omega] at r
  rw [r]

/-- Complete classification in the free two-source model. -/
theorem four_exact (hk : 2 ≤ k) (hz : z 0 = false) :
    Admits (pad true z k) (k+4) ↔ listed k (win z 4 0) = false := by
  have shorten (n : Nat) (hn : 2 ≤ n) (c : Bool) (u : Bits) :
      Live (pad c u (n+32)) (n+32+4) ↔ Live (pad c u n) (n+4) := by
    rw [live_tail c _ (by omega),live_tail c _ hn]
    constructor
    · rintro a j l h ⟨r,h0,h1,h2⟩
      refine a j l h ⟨r,(tail32 _ _ _ hn _ (by omega)).trans h0,
        fun i hi => (tail32 _ _ _ hn _ (by omega)).trans (h1 i hi),
        (tail32 _ _ _ hn _ (by omega)).trans h2⟩
    · rintro a j l h ⟨r,h0,h1,h2⟩
      refine a j l h ⟨r,(tail32 _ _ _ hn _ (by omega)).symm.trans h0,
        fun i hi => (tail32 _ _ _ hn _ (by omega)).symm.trans (h1 i hi),
        (tail32 _ _ _ hn _ (by omega)).symm.trans h2⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k < 34
    · exact short_exact hk small hz
    have per : Admits (pad true z k) (k+4) ↔ Admits (pad true z (k-32)) (k-32+4) := by
      have short (n : Nat) (hn : 2 ≤ n) :
          Admits (pad true z (n+32)) (n+32+4) ↔ Admits (pad true z n) (n+4) := by
        rw [admits_pad z (by omega),admits_pad z hn]
        simp only [shorten n hn]
      exact (show k-32+32 = k by omega) ▸ short (k-32) (by omega)
    have chain := per.trans (ih (k-32) (by omega) (by omega))
    unfold listed at chain
    rw [show (k-32)%32=k%32 by omega,show (k-32)%16=k%16 by omega] at chain
    exact chain

/-- The same two dates in an actual strip. No lower bound on either clock. -/
theorem run_catch {d : Nat → Column} {a b s t : Nat} (hd : Recurrence d) (wb : White d b)
    (room : a+2*(k+4) ≤ b) (hk : 2 ≤ k) (hz : z 0 = false)
    (obs : Same (pulse (source d b s) (source d b t)) (pad true z k) (k+4))
    (rule : listed k (win z 4 0) = true) :
    Catch d a b s ∨ Catch d a b t := by
  apply forced hd wb room
  rintro ⟨x,y,u,v,p⟩
  have adm : Admits (pad true z k) (k+4) :=
    ⟨x,y,u,v,fun i h => (p i h).trans (obs i h)⟩
  have h := (four_exact hk hz).mp adm
  rw [rule] at h; contradiction

end Ruliology.CellularAutomata.Rule30WhiteMasks

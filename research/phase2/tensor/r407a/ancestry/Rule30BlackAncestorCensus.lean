module
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public import Ruliology.CellularAutomata.Rule30InverseDoublingPause

/-!
# The ancestors of the all-black row repeat every 192 cells

Which rows become all black after h ticks? Every such row is periodic in space, and its period can
only double from one level to the one before. For 1 ≤ h ≤ 1,015,809 it divides 192
(`black_ancestor_period`).

Up to a shift, the ancestors at each of these depths are at most 39 rows. They are packed into one
integer, a ring of 192 cells each, and stepped forward together from the greatest depth. After each
tick the kernel checks that every predecessor of every ring is known (`good_sound`): the ring holds a
block 0 1^(3k+1) 0, which leaves one predecessor (`unique_of_block`), or a second predecessor is
exhibited, and there are never more than two (`two_predecessors`). `leaves.cpp` and `pack.py` find the
rows; the proof does not rely on them.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30BlackAncestorCensus
set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30InverseSpatialPeriod

/-! ## Synchronising blocks -/

/-- A white cell, then 3k+1 black cells to its west, then a white cell. -/
def Block (y : Int → Bool) (j : Int) (k : Nat) : Prop :=
  y j = false ∧ (∀ n : Nat, 1 ≤ n → n ≤ 3*k+1 → y (j-(n:Int)) = true) ∧ y (j-((3*k+2:Nat):Int)) = false

private theorem leftward (x : Int → Bool) (j : Int) : x (j-1) = xor (evol x 1 j) (x j || x (j+1)) :=
  Rule30Realization.rule_left _ _ _

/-- A block in the image makes the predecessor black just west of it. -/
theorem block_pins {x : Int → Bool} {j : Int} {k : Nat} (block : Block (evol x 1) j k) :
    x (j-((3*k+2:Nat):Int)-1) = true := by
  obtain ⟨w,b,w'⟩ := block
  have pair : ∀ i, i ≤ k → xor (x (j-((3*i:Nat):Int)-1)) (x (j-((3*i:Nat):Int)-2)) = true := by
    intro i
    induction i with
    | zero =>
      intro _
      have e0 := leftward x j
      have e1 := leftward x (j-1)
      rw [w] at e0
      rw [show evol x 1 (j-1)=true from b 1 (by omega) (by omega),show j-1-1=j-2 by omega,
        show j-1+1=j by omega] at e1
      simp only [Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      rw [e1,e0]
      cases x j <;> cases x (j+1) <;> rfl
    | succ i ih =>
      intro hi
      have p := ih (by omega)
      generalize hc : j-((3*i:Nat):Int)=c at p
      have e2 := leftward x (c-2)
      have e3 := leftward x (c-3)
      have e4 := leftward x (c-4)
      have b2 := b (3*i+2) (by omega) (by omega)
      have b3 := b (3*i+3) (by omega) (by omega)
      have b4 := b (3*i+4) (by omega) (by omega)
      rw [show j-((3*i+2:Nat):Int)=c-2 by omega] at b2
      rw [show j-((3*i+3:Nat):Int)=c-3 by omega] at b3
      rw [show j-((3*i+4:Nat):Int)=c-4 by omega] at b4
      rw [b2,show c-2-1=c-3 by omega,show c-2+1=c-1 by omega] at e2
      rw [b3,show c-3-1=c-4 by omega,show c-3+1=c-2 by omega] at e3
      rw [b4,show c-4-1=c-5 by omega,show c-4+1=c-3 by omega] at e4
      rw [show j-((3*(i+1):Nat):Int)-1=c-4 by omega,show j-((3*(i+1):Nat):Int)-2=c-5 by omega,e4,e3,e2]
      revert p
      cases x (c-1) <;> cases x (c-2) <;> decide
  have p := pair k (Nat.le_refl k)
  have e := leftward x (j-((3*k+2:Nat):Int))
  rw [w',show j-((3*k+2:Nat):Int)=j-((3*k:Nat):Int)-2 by omega,
    show j-((3*k:Nat):Int)-2+1=j-((3*k:Nat):Int)-1 by omega] at e
  rw [show j-((3*k+2:Nat):Int)-1=j-((3*k:Nat):Int)-2-1 by omega,e]
  revert p
  cases x (j-((3*k:Nat):Int)-1) <;> cases x (j-((3*k:Nat):Int)-2) <;> decide

/-- A periodic image that contains a block has one predecessor. -/
theorem unique_of_block {x z : Int → Bool} (same : evol x 1 = evol z 1) {p : Nat} (pos : 0 < p)
    (per : Period (evol x 1) p) {j : Int} {k : Nat} (block : Block (evol x 1) j k) : x = z := by
  funext i
  obtain ⟨n,hn⟩ : ∃ n : Nat, i-j+((3*k+3:Nat):Int) ≤ n := ⟨(i-j+((3*k+3:Nat):Int)).toNat,by omega⟩
  have wide : (n:Int) ≤ (n:Int)*(p:Int) := by
    have := Nat.mul_le_mul_left n pos
    rw [←Int.natCast_mul]
    omega
  have move (q : Int) : evol x 1 (q+(n:Int)*(p:Int))=evol x 1 q :=
    Rule30PeriodicPreimageDepth.shift_int per n q
  have far : Block (evol x 1) (j+(n:Int)*(p:Int)) k := by
    refine ⟨(move j).trans block.1,fun r h1 h2 => ?_,?_⟩
    · rw [show j+(n:Int)*(p:Int)-(r:Int)=j-(r:Int)+(n:Int)*(p:Int) by omega,move]
      exact block.2.1 r h1 h2
    · rw [show j+(n:Int)*(p:Int)-((3*k+2:Nat):Int)=j-((3*k+2:Nat):Int)+(n:Int)*(p:Int) by omega,move]
      exact block.2.2
  have far' := far
  rw [same] at far'
  exact white_determines_left same far.2.2 ((block_pins far).trans (block_pins far').symm) i (by omega)

/-! ## Packed rows

One integer holds 39 rows, each a ring of 192 cells with one spare bit. -/

def FULL : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff
def LOW : Nat := 0x4000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001
def HIGH : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe7fffffffffffffffffffffffffffffffffffffffffffffff3fffffffffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffffffffffffffffffe
def GUARD : Nat := 0x4000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000

/-- Every ring turned one cell east. -/
def rl (W : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft W 1) HIGH) (Nat.land (Nat.shiftRight W 191) LOW)
/-- Every ring turned one cell west. -/
def rr (W : Nat) : Nat :=
  Nat.lor (Nat.shiftRight (Nat.land W HIGH) 1) (Nat.shiftLeft (Nat.land W LOW) 191)
/-- One tick of rule 30 on every ring. -/
def next (W : Nat) : Nat := Nat.xor (rl W) (Nat.lor W (rr W))

/-- Row i of a packed integer, on the whole line. -/
def cell (W i : Nat) (j : Int) : Bool := W.testBit (193*i+(j%192).toNat)

private theorem masks : ((List.range 39).all fun i => (List.range 193).all fun b =>
    (HIGH.testBit (193*i+b) == decide (1 ≤ b ∧ b < 192)) && (LOW.testBit (193*i+b) == decide (b=0)) &&
    (FULL.testBit (193*i+b) == decide (b < 192)) && (GUARD.testBit (193*i+b) == decide (b=192)))
      = true := by decide +kernel

private theorem mask {i b : Nat} (hi : i < 39) (hb : b < 193) :
    HIGH.testBit (193*i+b) = decide (1 ≤ b ∧ b < 192) ∧ LOW.testBit (193*i+b) = decide (b=0) ∧
    FULL.testBit (193*i+b) = decide (b < 192) ∧ GUARD.testBit (193*i+b) = decide (b=192) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp masks i (List.mem_range.mpr hi)) b
    (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

private theorem rl_bit (W : Nat) {i b : Nat} (hi : i < 39) (hb : b < 192) :
    (rl W).testBit (193*i+b) = W.testBit (193*i+(if b=0 then 191 else b-1)) := by
  change ((W <<< 1 &&& HIGH) ||| (W >>> 191 &&& LOW)).testBit _ = _
  obtain ⟨h1,h2,_,_⟩ := mask hi (show b < 193 by omega)
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,h1,h2,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : b=0
  · subst h
    simp [Nat.add_comm]
  · rw [ite_eq_right h,show 193*i+b-1=193*i+(b-1) by omega]
    simp [h,hb,show 1 ≤ b by omega,show 1 ≤ 193*i+b by omega]

private theorem rr_bit (W : Nat) {i b : Nat} (hi : i < 39) (hb : b < 192) :
    (rr W).testBit (193*i+b) = W.testBit (193*i+(if b=191 then 0 else b+1)) := by
  change ((W &&& HIGH) >>> 1 ||| (W &&& LOW) <<< 191).testBit _ = _
  obtain ⟨h1,_,_,_⟩ := mask hi (show b+1 < 193 by omega)
  rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,
    show 1+(193*i+b)=193*i+(b+1) by omega,h1]
  by_cases h : b=191
  · subst h
    obtain ⟨_,l,_,_⟩ := mask hi (show 0 < 193 by omega)
    rw [show 193*i+191-191=193*i+0 by omega,l]
    simp
  · have l : (decide (193*i+b ≥ 191) && (W.testBit (193*i+b-191) && LOW.testBit (193*i+b-191)))=false := by
      by_cases big : 191 ≤ 193*i+b
      · obtain ⟨_,l,_,_⟩ := mask (i:=i-1) (b:=b+2) (by omega) (by omega)
        rw [show 193*i+b-191=193*(i-1)+(b+2) by omega,l]
        simp
      · simp [big]
    rw [l,ite_eq_right h]
    simp [show b+1 < 192 by omega]

private theorem place (j : Int) : ∃ b : Nat, b < 192 ∧ (j%192).toNat=b ∧ (b:Int)=j%192 :=
  ⟨(j%192).toNat,by omega,rfl,by omega⟩

theorem rl_cell (W : Nat) {i : Nat} (hi : i < 39) (j : Int) : cell (rl W) i j = cell W i (j-1) := by
  obtain ⟨b,hb,e,e'⟩ := place j
  unfold cell
  rw [e,rl_bit W hi hb]
  by_cases h : b=0
  · rw [ite_eq_left h,show ((j-1)%192).toNat=191 by omega]
  · rw [ite_eq_right h,show ((j-1)%192).toNat=b-1 by omega]

theorem rr_cell (W : Nat) {i : Nat} (hi : i < 39) (j : Int) : cell (rr W) i j = cell W i (j+1) := by
  obtain ⟨b,hb,e,e'⟩ := place j
  unfold cell
  rw [e,rr_bit W hi hb]
  by_cases h : b=191
  · rw [ite_eq_left h,show ((j+1)%192).toNat=0 by omega]
  · rw [ite_eq_right h,show ((j+1)%192).toNat=b+1 by omega]

private theorem cell_xor (A B i : Nat) (j : Int) : cell (Nat.xor A B) i j=xor (cell A i j) (cell B i j) :=
  Nat.testBit_xor ..
private theorem cell_or (A B i : Nat) (j : Int) : cell (Nat.lor A B) i j=(cell A i j || cell B i j) :=
  Nat.testBit_or ..
private theorem cell_and (A B i : Nat) (j : Int) : cell (Nat.land A B) i j=(cell A i j && cell B i j) :=
  Nat.testBit_and ..

theorem next_cell (W : Nat) {i : Nat} (hi : i < 39) : cell (next W) i = evol (cell W i) 1 := by
  funext j
  unfold next
  rw [cell_xor,cell_or,rl_cell W hi,rr_cell W hi]
  change _ = rule _ _ _
  unfold rule
  rfl

theorem cell_period (W i : Nat) : Period (cell W i) 192 := by
  intro j
  unfold cell
  rw [show ((j+(192:Nat))%192).toNat=(j%192).toNat by omega]

/-! ## The check -/

/-- Every ring of m has a cell set. -/
def full (m : Nat) : Bool := Nat.beq (Nat.land (Nat.add (Nat.land m FULL) FULL) GUARD) GUARD

private theorem low_half : ((List.range 39).all fun i =>
    decide (2*(FULL % 2^(193*i)) < 2^(193*i)) &&
    decide (FULL % 2^(193*i+193) = FULL % 2^(193*i)+(2^192-1)*2^(193*i))) = true := by decide +kernel

theorem full_sound {m : Nat} (h : full m = true) {i : Nat} (hi : i < 39) :
    ∃ b, b < 192 ∧ m.testBit (193*i+b) = true := by
  apply Classical.byContradiction
  intro no
  have quiet : ∀ b, b < 192 → m.testBit (193*i+b)=false := by
    intro b hb
    cases c : m.testBit (193*i+b)
    · rfl
    · exact absurd ⟨b,hb,c⟩ no
  have e : (m &&& FULL)+FULL &&& GUARD = GUARD := Nat.eq_of_beq_eq_true h
  have bit : ((m &&& FULL)+FULL).testBit (193*i+192)=true := by
    have g := (mask hi (show 192 < 193 by omega)).2.2.2
    have := congrArg (fun q => q.testBit (193*i+192)) e
    simp only [Nat.testBit_and,g] at this
    simpa using this
  have facts := List.all_eq_true.mp low_half i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨f1,f2⟩ := facts
  have small : (m &&& FULL) % 2^(193*i+193) ≤ FULL % 2^(193*i) := by
    have : (m &&& FULL) % 2^(193*i+193) = (m % 2^(193*i)) &&& (FULL % 2^(193*i)) := by
      apply Nat.eq_of_testBit_eq
      intro n
      rw [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow,
        Nat.testBit_mod_two_pow]
      by_cases h1 : n < 193*i
      · simp [h1,show n < 193*i+193 by omega]
      · by_cases h2 : n < 193*i+193
        · obtain ⟨b,rfl⟩ : ∃ b, n=193*i+b := ⟨n-193*i,by omega⟩
          have f := (mask hi (show b < 193 by omega)).2.2.1
          by_cases h3 : b < 192
          · simp [quiet b h3]
          · simp [f,h3]
        · simp [h1,h2]
    rw [this]
    exact Nat.and_le_right
  have top : ((m &&& FULL)+FULL) % 2^(193*i+193) < 2^(193*i+192) := by
    rw [Nat.add_mod,f2]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    have p : 2^(193*i+192)=2^192*2^(193*i) := by rw [Nat.pow_add,Nat.mul_comm]
    rw [p]
    generalize 2^(193*i)=u at *
    generalize (m &&& FULL) % 2^(193*i+193)=v at *
    generalize FULL % u=w at *
    omega
  have : (((m &&& FULL)+FULL) % 2^(193*i+193)).testBit (193*i+192)=true := by
    rw [Nat.testBit_mod_two_pow,bit]
    simp
  rw [Nat.testBit_lt_two_pow top] at this
  exact Bool.false_ne_true this

/-- Cells of X that are black with both neighbours white. -/
def lone (X : Nat) : Nat := Nat.xor X (Nat.land X (Nat.lor (rl X) (rr X)))

private theorem drop_and (a b : Bool) : xor a (a && b)=(a && !b) := by cases a <;> cases b <;> rfl

private theorem lone_sound {X i : Nat} (hi : i < 39) {j : Int} (h : cell (lone X) i j=true) :
    Block (cell X i) (j+1) 0 := by
  unfold lone at h
  rw [cell_xor,cell_and,drop_and,cell_or,rl_cell X hi,rr_cell X hi] at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  refine ⟨h.2.2,fun n h1 h2 => ?_,?_⟩
  · rw [show j+1-(n:Int)=j by omega]
    exact h.1
  · rw [show j+1-((3*0+2:Nat):Int)=j-1 by omega]
    exact h.2.1

/-- Black cells with exactly n black cells to their west before a white one. -/
def runs (X n : Nat) : Nat :=
  Nat.rec (Nat.xor X (Nat.land X (rl X))) (fun _ Z => Nat.land X (rl Z)) n

private theorem runs_sound {X i : Nat} (hi : i < 39) : ∀ (n : Nat) (j : Int), cell (runs X n) i j=true →
    (∀ t : Nat, t ≤ n → cell X i (j-(t:Int))=true) ∧ cell X i (j-((n+1:Nat):Int))=false := by
  intro n
  induction n with
  | zero =>
    intro j h
    change cell (Nat.xor X (Nat.land X (rl X))) i j=true at h
    rw [cell_xor,cell_and,drop_and,rl_cell X hi] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    refine ⟨fun t ht => ?_,h.2⟩
    rw [show j-(t:Int)=j by omega]
    exact h.1
  | succ n ih =>
    intro j h
    change cell (Nat.land X (rl (runs X n))) i j=true at h
    rw [cell_and,rl_cell _ hi,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := ih _ h.2
    refine ⟨fun t ht => ?_,?_⟩
    · cases t with
      | zero => simpa using h.1
      | succ t =>
        rw [show j-((t+1:Nat):Int)=j-1-(t:Int) by omega]
        exact a t (by omega)
    · rw [show j-((n+1+1:Nat):Int)=j-1-((n+1:Nat):Int) by omega]
      exact b

/-- East ends of the black runs of length 1, 4, …, 3k+1. -/
def ends (X k : Nat) : Nat :=
  Nat.rec (lone X) (fun k A => Nat.lor A
    (Nat.xor (runs X (3*(k+1))) (Nat.land (runs X (3*(k+1))) (rr X)))) k

private theorem ends_sound {X i : Nat} (hi : i < 39) : ∀ (k : Nat) (j : Int), cell (ends X k) i j=true →
    ∃ n, Block (cell X i) (j+1) n := by
  intro k
  induction k with
  | zero => exact fun j h => ⟨0,lone_sound hi h⟩
  | succ k ih =>
    intro j h
    change cell (Nat.lor (ends X k)
      (Nat.xor (runs X (3*(k+1))) (Nat.land (runs X (3*(k+1))) (rr X)))) i j=true at h
    rw [cell_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih j h
    · rw [cell_xor,cell_and,drop_and,rr_cell X hi] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨a,b⟩ := runs_sound hi _ j h.1
      refine ⟨k+1,h.2,fun n h1 h2 => ?_,?_⟩
      · rw [show j+1-(n:Int)=j-((n-1:Nat):Int) by omega]
        exact a _ (by omega)
      · rw [show j+1-((3*(k+1)+2:Nat):Int)=j-((3*(k+1)+1:Nat):Int) by omega]
        exact b

/-- Every ring turned p cells east. -/
def turn (W p : Nat) : Nat := Nat.rec W (fun _ Z => rl Z) p

private theorem turn_cell (W : Nat) {i : Nat} (hi : i < 39) (p : Nat) :
    ∀ j : Int, cell (turn W p) i j=cell W i (j-(p:Int)) := by
  induction p with
  | zero =>
    intro j
    change cell W i j=_
    rw [Int.natCast_zero,Int.sub_zero]
  | succ p ih =>
    intro j
    change cell (rl (turn W p)) i j=_
    rw [rl_cell _ hi,ih,show j-1-(p:Int)=j-((p+1:Nat):Int) by omega]

/-- Ring i as one integer. -/
def lane (W i : Nat) : Nat := Nat.mod (Nat.shiftRight W (Nat.mul 193 i)) (Nat.pow 2 192)

private theorem lane_bit (W i : Nat) {b : Nat} (hb : b < 192) :
    (lane W i).testBit b=W.testBit (193*i+b) := by
  change ((W >>> (193*i)) % 2^192).testBit b=_
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hb]

private theorem lane_top (W i : Nat) {b : Nat} (hb : ¬b < 192) : (lane W i).testBit b=false := by
  change ((W >>> (193*i)) % 2^192).testBit b=false
  rw [Nat.testBit_mod_two_pow]
  simp [hb]

private theorem lane_same {A B i j : Nat} (h : lane A i=lane B j) : cell A i=cell B j := by
  funext q
  obtain ⟨b,hb,e,_⟩ := place q
  unfold cell
  rw [e,←lane_bit A i hb,←lane_bit B j hb,h]

private theorem lane_differ {A B i j : Nat} (h : cell A i=cell B j) : lane A i=lane B j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 192
  · rw [lane_bit A i hb,lane_bit B j hb]
    have := congrFun h (b:Int)
    unfold cell at this
    rwa [show ((b:Int)%192).toNat=b by omega] at this
  · rw [lane_top A i hb,lane_top B j hb]

private theorem cell_of_bit {W i b : Nat} (hb : b < 192) : cell W i (b:Int)=W.testBit (193*i+b) := by
  unfold cell
  rw [show ((b:Int)%192).toNat=b by omega]

private theorem lane_some {W i : Nat} (h : Nat.beq (lane W i) 0=false) :
    ∃ q, cell W i q=true := by
  apply Classical.byContradiction
  intro no
  have : lane W i=0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hb : b < 192
    · rw [lane_bit W i hb,←cell_of_bit hb]
      cases t : cell W i (b:Int)
      · rfl
      · exact absurd ⟨_,t⟩ no
    · exact lane_top W i hb
  rw [this] at h
  exact absurd h (by decide)

private theorem white_ring {W i : Nat} (h : Nat.beq (lane W i) (Nat.sub (Nat.pow 2 192) 1)=false) :
    ∃ q, cell W i q=false := by
  apply Classical.byContradiction
  intro no
  have : lane W i=2^192-1 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hb : b < 192
    · rw [lane_bit W i hb]
      cases c : W.testBit (193*i+b)
      · refine absurd ⟨(b:Int),?_⟩ no
        unfold cell
        rwa [show ((b:Int)%192).toNat=b by omega]
      · simp [hb]
    · rw [lane_top W i hb]
      simp [hb]
  rw [this] at h
  exact absurd h (by decide +kernel)

/-- Ring i of X holds a white cell and has a second predecessor: ring j of Y turned p cells. -/
def pair (Y X i j p : Nat) : Bool :=
  Nat.beq (lane (turn X p) j) (lane X i) &&
    (!(Nat.beq (lane (turn Y p) j) (lane Y i)) && !(Nat.beq (lane X i) (Nat.sub (Nat.pow 2 192) 1)))

/-- All predecessors of ring i of X are known. -/
def known (Y X i : Nat) : Bool :=
  !(Nat.beq (lane (ends X 11) i) 0) || (List.range 39).any (fun j => pair Y X i j 0) ||
    [3,6,12,24,48,96].any (fun p => pair Y X i i p)

def slow (Y X : Nat) : Bool := full (ends X 11) || (List.range 39).all (known Y X)

/-- Apply g after computing x; zero means failure. -/
def force (x : Nat) (g : Nat → Nat) : Nat := Nat.rec 0 (fun n _ => g (Nat.succ n)) x

/-- One tick, or zero when a predecessor may be missing. -/
def good (Y : Nat) : Nat := force (next Y) fun X => cond (full (lone X)) X (cond (slow Y X) X 0)

/-- 2^k ticks. -/
def run (k : Nat) : Nat → Nat := Nat.rec good (fun _ r Y => force (r Y) r) k

/-- The predecessors of each ring of the next row are known. -/
def Covered (Y : Nat) : Prop := ∀ i, i < 39 → ∀ x : Int → Bool, evol x 1 = cell (next Y) i →
  ∃ j, j < 39 ∧ ∃ s : Int, ∀ q, x q = cell Y j (q+s)

private theorem force_pos {x : Nat} {g : Nat → Nat} (h : force x g ≠ 0) : x ≠ 0 ∧ force x g=g x := by
  cases x with
  | zero => exact absurd rfl h
  | succ n => exact ⟨by omega,rfl⟩

private theorem known_of_block {Y i : Nat} (hi : i < 39) {j : Int} {k : Nat}
    (b : Block (cell (next Y) i) j k) (x : Int → Bool) (hx : evol x 1=cell (next Y) i) :
    ∃ j, j < 39 ∧ ∃ s : Int, ∀ q, x q = cell Y j (q+s) := by
  have same : evol x 1=evol (cell Y i) 1 := hx.trans (next_cell Y hi)
  have := unique_of_block same (p:=192) (by decide) (by rw [hx]; exact cell_period _ _)
    (by rw [hx]; exact b)
  exact ⟨i,hi,0,fun q => by rw [this,Int.add_zero]⟩

private theorem known_of_pair {Y i j p : Nat} (hi : i < 39) (hj : j < 39)
    (h : pair Y (next Y) i j p=true) (x : Int → Bool) (hx : evol x 1=cell (next Y) i) :
    ∃ j, j < 39 ∧ ∃ s : Int, ∀ q, x q = cell Y j (q+s) := by
  unfold pair at h
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  have e := lane_same (Nat.eq_of_beq_eq_true h.1)
  have ne : cell (turn Y p) j ≠ cell Y i := fun c => by
    have := lane_differ c
    rw [this,Nat.beq_refl] at h
    exact absurd h.2.1 (by decide)
  have ih : evol (cell Y i) 1=evol x 1 := (hx.trans (next_cell Y hi)).symm
  have ij : evol (cell Y i) 1=evol (cell (turn Y p) j) 1 := by
    rw [←next_cell Y hi,←e]
    funext q
    rw [turn_cell _ hj,next_cell Y hj,show cell (turn Y p) j=fun q => cell Y j (q+(-(p:Int))) from
      funext fun q => by rw [turn_cell _ hj,Int.sub_eq_add_neg],translated,Int.sub_eq_add_neg]
  have cof : WhiteCofinal (evol (cell Y i) 1) := by
    obtain ⟨q,hq⟩ := white_ring h.2.2
    rw [next_cell Y hi] at hq
    exact frequent_of_period (p:=192) (by decide) (by rw [←next_cell Y hi]; exact cell_period _ _) hq
  rcases two_predecessors cof ih ij with a | a | a
  · exact ⟨i,hi,0,fun q => by rw [←a,Int.add_zero]⟩
  · exact absurd a.symm ne
  · exact ⟨j,hj,-(p:Int),fun q => by rw [a,turn_cell _ hj,Int.sub_eq_add_neg]⟩

private theorem known_of_ends {Y i : Nat} (hi : i < 39) (k : Nat) {q : Int}
    (h : cell (ends (next Y) k) i q=true) (x : Int → Bool) (hx : evol x 1=cell (next Y) i) :
    ∃ j, j < 39 ∧ ∃ s : Int, ∀ q, x q = cell Y j (q+s) := by
  obtain ⟨n,block⟩ := ends_sound hi k q h
  exact known_of_block hi block x hx

private theorem covered_of_full {Y k : Nat} (h : full (ends (next Y) k)=true) : Covered Y := by
  intro i hi x hx
  obtain ⟨b,hb,bit⟩ := full_sound h hi
  exact known_of_ends hi k ((cell_of_bit hb).trans bit) x hx

private theorem covered_of_known {Y : Nat} (h : (List.range 39).all (known Y (next Y))=true) :
    Covered Y := by
  intro i hi x hx
  have k := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold known at k
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  rcases k with (k | k) | k
  · rw [Bool.not_eq_true'] at k
    obtain ⟨q,hq⟩ := lane_some k
    exact known_of_ends hi _ hq x hx
  · obtain ⟨j,hj,t⟩ := List.any_eq_true.mp k
    exact known_of_pair hi (List.mem_range.mp hj) t x hx
  · obtain ⟨p,_,t⟩ := List.any_eq_true.mp k
    exact known_of_pair hi hi t x hx

theorem good_sound {Y : Nat} (h : good Y ≠ 0) : good Y=next Y ∧ Covered Y := by
  obtain ⟨_,e⟩ := force_pos h
  have e : good Y=cond (full (lone (next Y))) (next Y) (cond (slow Y (next Y)) (next Y) 0) := e
  rw [e] at h ⊢
  cases quick : full (lone (next Y))
  · rw [quick] at h
    cases c : slow Y (next Y)
    · rw [c] at h
      exact absurd rfl h
    · refine ⟨rfl,?_⟩
      unfold slow at c
      rw [Bool.or_eq_true] at c
      exact c.elim covered_of_full covered_of_known
  · exact ⟨rfl,covered_of_full (k:=0) quick⟩

/-! ## The ancestors of the black row -/

/-- Every ancestor of the all-black row at depth h is a ring of W, moved along the line. -/
def Holds (h W : Nat) : Prop := ∀ z : Int → Bool, evol z h = (fun _ => true) →
  ∃ i, i < 39 ∧ ∃ s : Int, ∀ q, z q = cell W i (q+s)

private theorem holds_step {h Y : Nat} (c : Covered Y) (H : Holds h (next Y)) : Holds (h+1) Y := by
  intro z black
  have b : evol (evol z 1) h = (fun _ => true) := by
    funext q
    rw [Rule30ZeroBoundaryBarriers.evol_restart z 1 h q,Nat.add_comm 1 h,black]
  obtain ⟨i,hi,s,hs⟩ := H _ b
  obtain ⟨j,hj,r,hr⟩ := c i hi (fun q => z (q+(-s))) (by
    funext q
    rw [translated,hs,show q+-s+s=q by omega])
  refine ⟨j,hj,s+r,fun q => ?_⟩
  have := hr (q+s)
  rw [show q+s+-s=q by omega] at this
  rw [this,show q+s+r=q+(s+r) by omega]

private theorem run_holds : ∀ (k : Nat) {h Y : Nat}, run k Y ≠ 0 → Holds h (run k Y) →
    (∀ d, d ≤ 2^k → ∃ W, Holds (h+d) W) ∧ Holds (h+2^k) Y := by
  intro k
  induction k with
  | zero =>
    intro h Y ne H
    obtain ⟨e,c⟩ := good_sound (Y:=Y) ne
    have H : Holds h (good Y) := H
    have top : Holds (h+1) Y := holds_step c (e ▸ H)
    refine ⟨fun d hd => ?_,top⟩
    rcases Nat.eq_zero_or_pos d with rfl | pos
    · exact ⟨_,H⟩
    · exact ⟨Y,by rwa [show d=1 by omega]⟩
  | succ k ih =>
    intro h Y ne H
    obtain ⟨n1,e⟩ := force_pos (g:=run k) (x:=run k Y) ne
    have H : Holds h (run k (run k Y)) := by
      rw [←e]
      exact H
    have ne : run k (run k Y) ≠ 0 := by
      rw [←e]
      exact ne
    obtain ⟨a,b⟩ := ih ne H
    obtain ⟨c,d⟩ := ih n1 b
    rw [show h+2^(k+1)=h+2^k+2^k by omega]
    refine ⟨fun r hr => ?_,d⟩
    by_cases le : r ≤ 2^k
    · exact a r le
    · obtain ⟨W,hW⟩ := c (r-2^k) (by omega)
      exact ⟨W,by rwa [show h+2^k+(r-2^k)=h+r by omega] at hW⟩

/-- The ancestors are known at depths 1 to 1 + 2^15 n, and at the last of these they are rings of W. -/
def Upto (n W : Nat) : Prop :=
  (∀ h, 1 ≤ h → h ≤ 1+32768*n → ∃ W, Holds h W) ∧ Holds (1+32768*n) W

private theorem extend {n A B : Nat} (H : Upto n A) (pos : Nat.beq A 0=false)
    (check : Nat.beq (run 15 B) A=true) : Upto (n+1) B := by
  have e := Nat.eq_of_beq_eq_true check
  have ne : run 15 B ≠ 0 := by
    rw [e]
    intro z
    rw [z] at pos
    exact absurd pos (by decide)
  obtain ⟨a,b⟩ := run_holds 15 (h:=1+32768*n) ne (by rw [e]; exact H.2)
  rw [show 1+32768*n+2^15=1+32768*(n+1) by omega] at b
  refine ⟨fun h h1 h2 => ?_,b⟩
  by_cases le : h ≤ 1+32768*n
  · exact H.1 h h1 le
  · obtain ⟨W,hW⟩ := a (h-(1+32768*n)) (by omega)
    exact ⟨W,by rwa [show 1+32768*n+(h-(1+32768*n))=h by omega] at hW⟩

private theorem first {W : Nat} (h : ((List.range 192).all fun b => W.testBit b == decide (b%3=2))=true) :
    Upto 0 W := by
  have H : Holds 1 W := by
    intro z black
    have per : Period z 3 := fun j =>
      Rule30VacuumGapAncestry.black_predecessor_period_three z (l:=j) (r:=j+3)
        (fun q _ _ => congrFun black q) j (by omega) (by omega)
    have read (q : Int) : cell W 0 q=decide (q%3=2) := by
      have := List.all_eq_true.mp h (q%192).toNat (List.mem_range.mpr (by omega))
      rw [beq_iff_eq] at this
      unfold cell
      rw [Nat.mul_zero,Nat.zero_add,this]
      exact decide_eq_decide.mpr (by omega)
    have e := leftward z 1
    have e' := leftward z 2
    rw [congrFun black 1] at e
    rw [congrFun black 2] at e'
    have p : z 3=z 0 := per 0
    simp only [Int.reduceSub,Int.reduceAdd] at e e'
    have all (q : Int) : z q=z (q%3) := Rule30PeriodicPreimageDepth.modulo_read per q
    have go (s : Int) (h0 : z 0=decide (s%3=2)) (h1 : z 1=decide ((1+s)%3=2))
        (h2 : z 2=decide ((2+s)%3=2)) : ∃ i, i < 39 ∧ ∃ s : Int, ∀ q, z q=cell W i (q+s) := by
      refine ⟨0,by decide,s,fun q => ?_⟩
      rw [read,all]
      rcases (by omega : q%3=0 ∨ q%3=1 ∨ q%3=2) with c | c | c <;> rw [c]
      · rw [h0]; exact decide_eq_decide.mpr (by omega)
      · rw [h1]; exact decide_eq_decide.mpr (by omega)
      · rw [h2]; exact decide_eq_decide.mpr (by omega)
    rw [p] at e'
    cases a : z 0 <;> cases b : z 1 <;> cases c : z 2 <;> rw [a,b,c] at e e' <;>
      first
      | exact absurd e (by decide)
      | exact absurd e' (by decide)
      | exact go 0 (by rw [a]; decide) (by rw [b]; decide) (by rw [c]; decide)
      | exact go 1 (by rw [a]; decide) (by rw [b]; decide) (by rw [c]; decide)
      | exact go 2 (by rw [a]; decide) (by rw [b]; decide) (by rw [c]; decide)
  exact ⟨fun h h1 h2 => ⟨W,by rwa [show h=1 by omega]⟩,H⟩

/-! ## The census -/

private def w0 : Nat := 0x2492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249248924924924924924924924924924924924924924924924924492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249124924924924924924924924924924924924924924924924892492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249224924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492489249249249249249249249249249249249249249249249244924924924924924924924924924924924924924924924922492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249248924924924924924924924924924924924924924924924924492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249124924924924924924924924924924924924924924924924892492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249224924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492489249249249249249249249249249249249249249249249244924924924924924924924924924924924924924924924922492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249248924924924924924924924924924924924924924924924924492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249124924924924924924924924924924924924924924924924892492492492492492492492492492492492492492492492449249249249249249249249249249249249249249249249224924924924924924924924924924924924924924924924912492492492492492492492492492492492492492492492489249249249249249249249249249249249249249249249244924924924924924924924924924924924924924924924922492492492492492492492492492492492492492492492491249249249249249249249249249249249249249249249248924924924924924924924924924924924924924924924924
private def w1 : Nat := 0x223344db5b2751c9c4c5da6f623344db5b2751c9c4c5da6f5119a26dad93a8e4e262ed37b119a26dad93a8e4e262ed37aa0128282304f3d8b3a88f4f0a0128282304f3d8b3a88f4f01ac75f7af7a173e5722791961ac75f7af7a173e57227919604e7f6db001af645fa7ead4484e7f6db001af645fa7ead448fb7219db2a8fafccc8b0e1f2fb7219db2a8fafccc8b0e1f2109f12ac258713dbdb0a79d7109f12ac258713dbdb0a79d77b0d10038d43dd9ad068a3287b0d10038d43dd9ad068a3283d868801c6a1eecd683451943d868801c6a1eecd6834519411be44d4353ad653b944c2b911be44d4353ad653b944c2b903f16fa25a3a0fb663ef337473f16fa25a3a0fb663ef3374722c820ceb91697ed2b27cc0ca2c820ceb91697ed2b27cc0caf66334c7615ef66334c7615ef66334c7615ef66334c7615d6e07805cec01c5a892d781a76e07805cec01c5a892d781a675bb80230c1f2f340d02e89b75bb80230c1f2f340d02e89b3addc011860f979a0681744dbaddc011860f979a0681744d946de7e8b899176b7369f76e146de7e8b899176b7369f76e0f08c6355fad246f8c3b76ae4f08c6355fad246f8c3b76ae4f42b3483d003e152e9bff92ff42b3483d003e152e9bff92f4ace61759f6352060bd01900cace61759f6352060bd019009c490060325e8e113e2a86abdc490060325e8e113e2a86abd93fb73112c86aa1608feaf4993fb73112c86aa1608feaf48643fbd6c4d13243fb9d58b4d643fbd6c4d13243fb9d58b4d09a2eb65631cbeae04e7625809a2eb65631cbeae04e76258248ef5e85d7ef1636d3b304f648ef5e85d7ef1636d3b304f5039b162b9af564b8e0305db7039b162b9af564b8e0305db6625ee470976a2bd7050322af625ee470976a2bd7050322af45c3ceb84112152d16bdca54c5c3ceb84112152d16bdca54b775b36b44089bc7e5e5f17ef775b36b44089bc7e5e5f17edea8ef596b8afea8ef596b8afea8ef596b8afea8ef596b8aef5477acb5c57f5477acb5c57f5477acb5c57f5477acb5c577aa3bd65ae2bfaa3bd65ae2bfaa3bd65ae2bfaa3bd65ae2bbd51deb2d715fd51deb2d715fd51deb2d715fd51deb2d715d3b0a2f8a6eb5a4cbb568bef33b0a2f8a6eb5a4cbb568bef2e19a2bb724b8d0c93578544be19a2bb724b8d0c93578544b2f4ff60b7f88fddf1870872caf4ff60b7f88fddf1870872cac653c0b0afd2c653c0b0afd2c653c0b0afd2c653c0b0afd16329e05857e96329e05857e96329e05857e96329e05857e8eb421520eb5d33bc19bb42e4eb421520eb5d33bc19bb42e4
private def w2 : Nat := 0x35249c7d3fbc5d4ed6e7c07a35249c7d3fbc5d4ed6e7c07a1a924e3e9fde2ea76b73e03d1a924e3e9fde2ea76b73e03d05079ec3b96b2865dc3ef7c485079ec3b96b2865dc3ef7c487d400175b49b7022ac8c8b83fd400175b49b7022ac8c8b83a78ead7de5841b7826e326f2a78ead7de5841b7826e326f294f5bdb5812c7fe360e089cd74f5bdb5812c7fe360e089cd6aabdab53f2387536ffb698b0aabdab53f2387536ffb698b03e76669bf20127aaf95dd5fa3e76669bf20127aaf95dd5fa1f3b334df90093d57caeeafd1f3b334df90093d57caeeafd1dd2a1f55be8db4e65e2c1d95dd2a1f55be8db4e65e2c1d94d60db430fc783273f10c6b9cd60db430fc783273f10c6b9c0d31d83101aff5291577160f8d31d83101aff5291577160fb61cd70e29b67094ea3b854ab61cd70e29b67094ea3b854a960ae5fb35b941ce18cfee61b60ae5fb35b941ce18cfee61a8268974fd5a99d904760c4688268974fd5a99d904760c46841344ba7ead4cec823b0623441344ba7ead4cec823b062340addef6b154a5a5c64bff7050addef6b154a5a5c64bff7051793dd7f406b295d0dc47a6a5793dd7f406b295d0dc47a6a4f54113817c068a2fa4b25f8df54113817c068a2fa4b25f8d3026b9f9bdc2b61c6c1e2d55b026b9f9bdc2b61c6c1e2d559c9911e82223a7cd3c7e6788dc9911e82223a7cd3c7e6788c9f0d3ee6961a9b8b53a537649f0d3ee6961a9b8b53a537643ed175828d9598e59d6a9ae43ed175828d9598e59d6a9ae452dea7032215cd3cf7db99d252dea7032215cd3cf7db99d23a1b1599b5448383aa7cd302ba1b1599b5448383aa7cd3029e1267c01c26a769a9b43a20be1267c01c26a769a9b43a20a6707d05422ecd5ea1dc64d3f6707d05422ecd5ea1dc64d3f07f452748f502d99164a175d07f452748f502d99164a175d12b03ae11eb8b8d8a569c243d2b03ae11eb8b8d8a569c243dc9bf566a06229850c267bf6dc9bf566a06229850c267bf6c6e3a4ba67599806aeb8130a96e3a4ba67599806aeb8130a90432edf9454e47278129fca80432edf9454e47278129fca81a9ba534a984ca9798aae33dda9ba534a984ca9798aae33dc238eaaef3c4bef7cac1a438e238eaaef3c4bef7cac1a438e48c7a9ccd7421a7e756e81e948c7a9ccd7421a7e756e81e975600e1654c1fb7ac72cf46775600e1654c1fb7ac72cf467286977077df72e85c1738a85e86977077df72e85c1738a85d434bb83befb9742e0b9c542f434bb83befb9742e0b9c542eb8033505a2c081b4430f7b09b8033505a2c081b4430f7b09
private def w3 : Nat := 0x232ce66cff5e2d62a7022e57632ce66cff5e2d62a7022e57519673367faf16b15381172bb19673367faf16b15381172baf153823e11c7831724f2a9e8f153823e11c7831724f2a9e8182b4f7d95384e2603d184f0182b4f7d95384e2603d184f02c7c5447acaabf18fc79506aec7c5447acaabf18fc79506ad2fb4980b5d585c71f9253d912fb4980b5d585c71f9253d90a55c5b6c6fa06701bf9f11c5a55c5b6c6fa06701bf9f11c566f6186ac76f72476db516afe6f6186ac76f72476db516afb37b0c3563b7b923b6da8b57f37b0c3563b7b923b6da8b57ccaaaff944035944236d32756caaaff944035944236d3275679ddb193bd27c6616d4b9b5179ddb193bd27c6616d4b9b516efbfb3badafac3d00ae50016efbfb3badafac3d00ae5001382895a2d624bbdf44a3b82e782895a2d624bbdf44a3b82e5b5a9c83aaf4055e1acebe585b5a9c83aaf4055e1acebe584ce715038fe7e1bc0a5e38110ce715038fe7e1bc0a5e381106738a81c7f3f0de052f1c0886738a81c7f3f0de052f1c0880f160b3dae2038989f75d7a80f160b3dae2038989f75d7a81b6333dfe6fd20ca8a789bc1fb6333dfe6fd20ca8a789bc1e47fce8bcbb49dc274dde6fc647fce8bcbb49dc274dde6fc607c0802082cf462ce8a4381387c0802082cf462ce8a4381390d9e85dfa49bd9a76236ffe90d9e85dfa49bd9a76236ffe99ed3b4962b1ba7ec8f31282f9ed3b4962b1ba7ec8f31282e02c85efc48e8cbac2716f0e602c85efc48e8cbac2716f0e66b402dfce6c4d2c6bbf23d6feb402dfce6c4d2c6bbf23d6f8a81f1f303b2281b569621dd4a81f1f303b2281b569621dd58c7b35da589cc7c6afe5c8578c7b35da589cc7c6afe5c856c1f507100fef820cb3fbe5c7c1f507100fef820cb3fbe5c778c0eadb2bd4a0607534e909f8c0eadb2bd4a0607534e90995c5852525fb31d951bc47d5d5c5852525fb31d951bc47d5da16471e233f859a958b77e45a16471e233f859a958b77e4456bb89bda0642cfdeca8fc7c56bb89bda0642cfdeca8fc7c18f3dd2158bf283e261ff18e98f3dd2158bf283e261ff18ea1df6db9cc60020c608fc8e1a1df6db9cc60020c608fc8e1963efeb4cebc65d40512c570563efeb4cebc65d40512c5704a8709b16b1ed49465cb86498a8709b16b1ed49465cb864985e6fa9e24b717d5dcf3701b9de6fa9e24b717d5dcf3701b9a9a8b4665ba5e276efe95f7669a8b4665ba5e276efe95f7654d45a332dd2f13b77f4afbb34d45a332dd2f13b77f4afbb2f6897ca480219816a2c129d4f6897ca480219816a2c129d4
private def w4 : Nat := 0x25b48c0c40cdc1a232badb8ea5b48c0c40cdc1a232badb8e92da46062066e0d1195d6dc752da46062066e0d1195d6dc74137554a2bd9c2d632b0d7a7e137554a2bd9c2d632b0d7a7e76d2cbc883fb2f72e1516b0b76d2cbc883fb2f72e1516b0b3bbd76a48f5dbae6cfcd8afdbbbd76a48f5dbae6cfcd8afd87e49bf7f30659ec8baa8126a7e49bf7f30659ec8baa8126a866ec62e185efd50d7a30464866ec62e185efd50d7a30464207c978d3ef0ed1e99780af5a07c978d3ef0ed1e99780af5903e4bc69f78768f4cbc057ad03e4bc69f78768f4cbc057ac3b926eebd4b6c4c14e16a3983b926eebd4b6c4c14e16a3985ea71320421a24c833d0a21f5ea71320421a24c833d0a21f4d1050f1cf57f42ab874758dcd1050f1cf57f42ab874758d803d0d1f16010af44686c889003d0d1f16010af44686c8891a1791f88a30d1865e67109dba1791f88a30d1865e67109da14613942f1df50abff1d8d6614613942f1df50abff1d8d660a309ca178efa855ff8ec6b30a309ca178efa855ff8ec6b30893c1eeab3b5d6557274dbc8893c1eeab3b5d6557274dbc9f21c0496f53e1961c619b663f21c0496f53e1961c619b662ef031c263c384d7b40a8a935ef031c263c384d7b40a8a93532ffffffdc0bce2cdec8d1b432ffffffdc0bce2cdec8d1b42174e6493c1a64cf212e46956174e6493c1a64cf212e46954d1309c1f4241b1f8de58983cd1309c1f4241b1f8de58983ce76fb45f0782f2cf9ad29932e76fb45f0782f2cf9ad299325cbf5507d3c11a2f6871ae32dcbf5507d3c11a2f6871ae32bad36ea18574d25f564359047ad36ea18574d25f564359044cfc2af7f469cd6a00509f8cccfc2af7f469cd6a00509f8cc90b0bfefb127cfc60e7e16bc90b0bfefb127cfc60e7e16bc0c3da07746ed76ac2afbb8460c3da07746ed76ac2afbb8462f070e74eace24d0540fa908af070e74eace24d0540fa9088439ba090523ea6f98a4c3846439ba090523ea6f98a4c3846fd9efac36eef06cb79f3ff76fd9efac36eef06cb79f3ff76330c9da15a130c64e2bcfd14b30c9da15a130c64e2bcfd149a58c966b0f4549a94493ea79a58c966b0f4549a94493ea7952f23476872921a07c65424f52f23476872921a07c65424ec9210e246d34d40e13d4405fad76df8f282626feabef8531108ca02381807140b6092392108ca02381807140b60923922efae0c4974a93a3bf105091aefae0c4974a93a3bf105091977d70624ba549d1df882848d77d70624ba549d1df882848ce610151881c97ba3469cc698e610151881c97ba3469cc698
private def w5 : Nat := 0x3d5655e467f3dc8352300be8fd5655e467f3dc8352300be8deab2af233f9ee41a91805f47eab2af233f9ee41a91805f46ca2ebff445baf665ec4da0a0ca2ebff445baf665ec4da0a01798234a74bbf75ee25ff2bb9798234a74bbf75ee25ff2bb9dfdee9340f487e6b16bf11b5dfdee9340f487e6b16bf11b561e51668061787f799ff744161e51668061787f799ff74408e4fffa78b4b86fe4ee406bf8e4fffa78b4b86fe4ee406bf74e208785d83716a79eed21d74e208785d83716a79eed21d3a71043c2ec1b8b53cf7690eba71043c2ec1b8b53cf7690e83f0e5bb51f69fa2baadff9e23f0e5bb51f69fa2baadff9e2037dc2a505a95657664d2d97037dc2a505a95657664d2d9739aa871ec9d8ffb4144c470fb9aa871ec9d8ffb4144c470f99b2ed4c22b732badc8e772499b2ed4c22b732badc8e77248eae8ac23b6fdb95d70395d6aeae8ac23b6fdb95d70395d6a2311e2f57cd3b99b77cb232f2311e2f57cd3b99b77cb232f1188f17abe69dccdbbe591979188f17abe69dccdbbe59197bd3d99e63af2bf4154aea945fd3d99e63af2bf4154aea945db10b055e02686393db3c9ac9b10b055e02686393db3c9ac8d01a8213fb5caf2878e21adcd01a8213fb5caf2878e21adc2c0cd914374415f1c5fc14bb2c0cd914374415f1c5fc14bb15bc480c878c36d87b77840395bc480c878c36d87b77840385a945e7f9cd918833c666dd85a945e7f9cd918833c666dd80353a386673e2d0295733edb0353a386673e2d0295733edb239f13a90d4059badd411b6a239f13a90d4059badd411b6a27173fe244340d91526b9ed6a7173fe244340d91526b9ed680e952de539e8e7525fb83b5c0e952de539e8e7525fb83b5c447c0141824b8cec0a726153447c0141824b8cec0a726153151229a0ac10eace3091386c951229a0ac10eace3091386cbae5c4e4e3e2dedb75d56f3cfae5c4e4e3e2dedb75d56f3cdf222412c160ae5f7e3016d29f222412c160ae5f7e3016d2806a860d187d7a7f87e70ae4506a860d187d7a7f87e70ae457aa9a3eb157c4be5a99569e87aa9a3eb157c4be5a99569e83796cc674c14ceab54dc84b3b796cc674c14ceab54dc84b3803d215672d5ee3399a39d37003d215672d5ee3399a39d370e3c1eaffc690ba112e9e8b9adcaf3f051a4d858ae13092304cb1e644d4ef14c304bd1d0b4cb1e644d4ef14c304bd1d0b09f017c7d73c36865423a8f6c9f017c7d73c36865423a8f6c4f80be3eb9e1b432a11d47b64f80be3eb9e1b432a11d47b6408d786fe52e91b0982bbc79408d786fe52e91b0982bbc79
private def w6 : Nat := 0xba03d3fe8208b6853325ec78ba03d3fe8208b6853325ec785d01e9ff41045b429992f63c5d01e9ff41045b429992f63c5e730827e6a6d4c0d8658eed5e730827e6a6d4c0d8658eed4b282844bad0bdff46b54bf04b282844bad0bdff46b54bf01a7ec40b4a90341178578c165a7ec40b4a90341178578c16459b1e2f9f03b622136af89d659b1e2f9f03b622136af89d6f5dd7b2ed9938faa679ac3ddf5dd7b2ed9938faa679ac3dd105cb24c2278d6c5d327df95905cb24c2278d6c5d327df95882e5926113c6b62e993efcac82e5926113c6b62e993efcacffefef950d7bb47c2807eba0ffefef950d7bb47c2807eba0ca87874219389f0f8d92ec14ca87874219389f0f8d92ec140d8f42529bd25667f9bd86c50d8f42529bd25667f9bd86c53e88622bb8fcbd045b720f79be88622bb8fcbd045b720f7999c746a860c59bed3ac8e11e79c746a860c59bed3ac8e11e6d3d14e73311f34f03e8191a3d3d14e73311f34f03e8191a369e8a739988f9a781f40c8d1e9e8a739988f9a781f40c8d1b1d9fe3f39e1f776f4b13890f1d9fe3f39e1f776f4b13890d01abe3026c8f11fe0699139b01abe3026c8f11fe0699139a4f743748742da5be4b55e5dc4f743748742da5be4b55e5dc7cb1058b34e25a5f653345e6fcb1058b34e25a5f653345e6a392bdc4babefe15c16def01e392bdc4babefe15c16def01da58d0e0a76e0538d902e4701a58d0e0a76e0538d902e4700dd924988f40189cdb2e9d57fdd924988f40189cdb2e9d57f57aa2ee305aebef7cc17bbd2d7aa2ee305aebef7cc17bbd2a93f5b91ae152244c5b66f1ba93f5b91ae152244c5b66f1b9793c23ef34d7783d092ceec3793c23ef34d7783d092ceec20284367218f05cbe141c553d0284367218f05cbe141c553d2c62f29da1f26a283590eb82ac62f29da1f26a283590eb82bc613a302772ef7cadf034687c613a302772ef7cadf034684285d687192a448b7b0f5eabe285d687192a448b7b0f5eabe6574735ec23b228195c03a506574735ec23b228195c03a5050651e9dcf15e7710008ca6e50651e9dcf15e7710008ca6e2ff689a21eb6b9d4c3118cd0eff689a21eb6b9d4c3118cd0d6403a4c98ca6ba20f2c6f9a36403a4c98ca6ba20f2c6f9a2016bc458bd0e433c3d789a3c3426e73f29b7f9956e36565c011dc80ebcadc1cef83ef016011dc80ebcadc1cef83ef0162659c27b52585ae633e136b76659c27b52585ae633e136b7532ce13da92c2d7319f09b5bb32ce13da92c2d7319f09b5ba325fb9878e4673807631c21a325fb9878e4673807631c21a
private def w7 : Nat := 0x3f6dc522532c5f4eb3a018c8bf6dc522532c5f4eb3a018c89fb6e29129962fa759d00c645fb6e29129962fa759d00c6449e730dac4994cd5a063efef19e730dac4994cd5a063efef12962bf496d402cb33179cf81a962bf496d402cb33179cf81a78d9f70a9d205c56adad25e278d9f70a9d205c56adad25e1da554d102193f3cace24983dda554d102193f3cace24983c2252c7046af96bf5c1fbef0a2252c7046af96bf5c1fbef0a081f1b1e359479ead5932eec081f1b1e359479ead5932eec040f8d8f1aca3cf56ac99776040f8d8f1aca3cf56ac9977619bb21c988a68738bb3f4d06d9bb21c988a68738bb3f4d06c94d948ebb91d3804fbb202c594d948ebb91d3804fbb202c52e683d8d397101effde88dee2e683d8d397101effde88dee1361b7c9205c2dff4ab582131361b7c9205c2dff4ab582130aaacf50fdb2a8466582261e6aaacf50fdb2a8466582261e61d5ed7cfeae76ccb921eab6f1d5ed7cfeae76ccb921eab6f0eaf6be7f573b665c90f55b78eaf6be7f573b665c90f55b7b868477f10e0afc7dfbc54573868477f10e0afc7dfbc54571cf9222b609f3dd5c97539079cf9222b609f3dd5c975390780bb2f1bf3f06613d5c7f895d0bb2f1bf3f06613d5c7f895d1238149e925dc7e7ccf681809238149e925dc7e7ccf6818080596cb3cb73dd210d82c37a40596cb3cb73dd210d82c37a5dc33b17cfb222a32cb8dcfcfdc33b17cfb222a32cb8dcfcee638322e7ef28295b30fc4efe638322e7ef28295b30fc4ef0593fe5e914ad60868b0c4270593fe5e914ad60868b0c4273e2a49b4a867103d3e0ea6427e2a49b4a867103d3e0ea6425b5d5440bf32c722949336167b5d5440bf32c7229493361663495eda2b5a2a560210d467c3495eda2b5a2a560210d467c188b2e7bba4de264c3afd808188b2e7bba4de264c3afd8082fff7944535f1b81756c6dbe2fff7944535f1b81756c6dbe0da03c5849aea99330ee8f0b2da03c5849aea99330ee8f0b27d7bc7395065cf5772b005fc7d7bc7395065cf5772b005fc359d6a40392e5a1c50dff84a359d6a40392e5a1c50dff84a0ee96742f0365ab38ce01ee2cee96742f0365ab38ce01ee2c0e53bbfbfc5dfffd87dde2fa0e53bbfbfc5dfffd87dde2fab628bbd09e2a9247e5cbbf23f5f5a0bb318d07ebd19a02a80881860d2ecaf26d12eef8800881860d2ecaf26d12eef88016351fc8702a34b0c5e6473696351fc8702a34b0c5e647368aba20523f1b4137d351225b0aba20523f1b4137d351225b064e615a8dad92e8bf1098b5364e615a8dad92e8bf1098b53
private def w8 : Nat := 0x1db02d3b44d2c248777699571db02d3b44d2c248777699570ed8169da26961243bbb4cab8ed8169da26961243bbb4cab8d8db29f660171f76c627f3d6d8db29f660171f76c627f3d64e12aca22c37aabc0dfae9acce12aca22c37aabc0dfae9ac8d47f310d877c0782ab3251dcd47f310d877c0782ab3251dd5c6870f20ce1b826f7f394e95c6870f20ce1b826f7f394e868689c7ae14c2844a21102ca68689c7ae14c2844a21102ca3598db2317b38e85aad6f826b598db2317b38e85aad6f8269acc6d918bd9c742d56b7c135acc6d918bd9c742d56b7c1352cab03d287212e90c9121fd52cab03d287212e90c9121fd44a7bfa900c4ae9ebddefe5f04a7bfa900c4ae9ebddefe5f0549b9608096880a7a1104b9a549b9608096880a7a1104b9a1206b46d734f90ee9969c0751206b46d734f90ee9969c0751c0f4ee09823cbe92daef9c35c0f4ee09823cbe92daef9c349ca50c72b9ef100405d8eb6b9ca50c72b9ef100405d8eb6b4e5286395cf7880202ec75b5ce5286395cf7880202ec75b5b3d64ccce37769c9651d8393b3d64ccce37769c9651d839398d7739db442676f5b7f5f2638d7739db442676f5b7f5f2627820366fca8fcff5db57f1717820366fca8fcff5db57f171795e98b28e14b48b4cd101aef95e98b28e14b48b4cd101aeb8e69da9dba7dfbac72c252ff8e69da9dba7dfbac72c252fd0c5fdd43c1a364361c6160590c5fdd43c1a364361c616058fd59deff39a0b482a23d89e7fd59deff39a0b482a23d89e7113094bf5ef0b9f11d881a09913094bf5ef0b9f11d881a09aa60dce2b6522e7a4b1a09cc6a60dce2b6522e7a4b1a09cc4970ea0e7472064fc6ebb4846970ea0e7472064fc6ebb4846a467029141cf0f2344238560a467029141cf0f234423856017a3dfd8bc036caf10025a3797a3dfd8bc036caf10025a378b54a77de5701302dad0e7a70b54a77de5701302dad0e7a71c2d59d5f29bdad28b7538013c2d59d5f29bdad28b7538012eec1aa8158c149804cafd036eec1aa8158c149804cafd0367fce481e8e6d0978c5d5173c7fce481e8e6d0978c5d5173c17748249d419af5efe96da8357748249d419af5efe96da835194297a365f890d274ed703d194297a365f890d274ed703c0069ac8d2523e3a07fea6eeb792fe31bef7cdbc0837e2fdd46e9249657661c06698324a246e9249657661c06698324a209fa54b908025079862edf8509fa54b908025079862edf85166c870c31c1912829f69a10d66c870c31c1912829f69a10c6dcff062c5aff3e6bc05110a6dcff062c5aff3e6bc05110a
private def w9 : Nat := 0xf046e20cac85f3bb378acae0f046e20cac85f3bb378acae0782371065642f9dd9bc56570782371065642f9dd9bc56570ea78dbeb547b0aba93922f59ea78dbeb547b0aba93922f593525e5278d5dff41104949783525e5278d5dff41104949780355f848cfc4acf8830790434355f848cfc4acf883079043512318dc32781b67beac0fc2d12318dc32781b67beac0fc2c62b0a2c9ef2d15255777fa3962b0a2c9ef2d15255777fa39202baa61222e59276a35c486a02baa61222e59276a35c4869015d53091172c93b51ae2435015d53091172c93b51ae24343a720d08bd2a47dda14afbb43a720d08bd2a47dda14afbb4cde87af4f235d0c91fd5c7dccde87af4f235d0c91fd5c7dc3d4cfa21dd6e70e87854864abd4cfa21dd6e70e87854864a9c779c9616403f7c1c02b0621c779c9616403f7c1c02b06205813bf772c34ff5518feb1c05813bf772c34ff5518feb1c0051350b313092a01bbc56847051350b313092a01bbc568470289a85989849500dde2b4238289a85989849500dde2b423ac3149d240ecb2f8a07624d8ec3149d240ecb2f8a07624d8df136f7252d214668a93ccbbff136f7252d214668a93ccbbed3a729ba3001266bf9f038b1d3a729ba3001266bf9f038b1071b5fd2904ff7991ae2b2df871b5fd2904ff7991ae2b2dfb2c78b2059e450cfe23d508432c78b2059e450cfe23d508406c3e4e30a4824db479a202ca6c3e4e30a4824db479a202caf9d3ea39baf7df9642a16dbbf9d3ea39baf7df9642a16dbb495097d9e051f2197059f3c3c95097d9e051f2197059f3c386388d2c4048fba59d3966c6c6388d2c4048fba59d3966c6c7bcb4870b939b3831d0ec7927bcb4870b939b3831d0ec7920819a88a1d4d323f676c35700819a88a1d4d323f676c35707ce6ee6ed494e4a88a7a81affce6ee6ed494e4a88a7a81afb43bfe7681aac66f13f31aa2f43bfe7681aac66f13f31aa2da2f914c3a84f76780398c81da2f914c3a84f76780398c81c9d4db4b5e3168f269234ee4c9d4db4b5e3168f269234ee4c39da7eea9198e819f4207ab539da7eea9198e819f4207ab50ab8fca7332edb73029bcf574ab8fca7332edb73029bcf575f67bdc03ea232c057dd3a699f67bdc03ea232c057dd3a698a80147e26490eed4315b418c1c43ed7b97993202d85d5865318603d18b640c4a162c73cd318603d18b640c4a162c73cd195fbedfd04bd44073021a20595fbedfd04bd44073021a205e9b069977fabd94cbc5d8ccbe9b069977fabd94cbc5d8cca35a10cf5c737534b87ffed2d35a10cf5c737534b87ffed2d
private def w10 : Nat := 0x55f81333f0c67c48270b8fac55f81333f0c67c48270b8fac2afc0999f8633e241385c7d62afc0999f8633e241385c7d68abf85f1c2d98534ae5f27a08abf85f1c2d98534ae5f27a03ecdf5903267b7427bde1d76becdf5903267b7427bde1d76b46fa5ee6a324afce027b4e1f46fa5ee6a324afce027b4e1deb21624c1f8e315c95750e9feb21624c1f8e315c95750e9ea3aae82a6662c8d179ebd25aa3aae82a6662c8d179ebd25a73d030df816429c9c8b7b31d73d030df816429c9c8b7b31d39e8186fc0b214e4e45bd98eb9e8186fc0b214e4e45bd98e8d46448be4cd655958278c1bcd46448be4cd655958278c1bc40d4fb7659b4f08a34a5931540d4fb7659b4f08a34a59315126b591e8fa134777066b975126b591e8fa134777066b97512ef4e991090ed151fe1eaad92ef4e991090ed151fe1eaad8ab26f0a963aa669cf920a9a8ab26f0a963aa669cf920a9a862844b0ab5326e7b454ed07862844b0ab5326e7b454ed078314225855a99373da2a7683c314225855a99373da2a7683c182cef6eb8f11108b54ad21c982cef6eb8f11108b54ad21c8dded7e5dc746a25b2fd9292added7e5dc746a25b2fd9292aace91c5f945c6c728aeaeb7bace91c5f945c6c728aeaeb7b43cf58332be40980ddacaef743cf58332be40980ddacaef72d68060eacc1412c61692260ed68060eacc1412c61692260c7a0d1912ffc0bfad1e15e7b07a0d1912ffc0bfad1e15e7b05ad26764349d2a3b34180a885ad26764349d2a3b34180a883e9252130e2f0f5e2e72078abe9252130e2f0f5e2e72078aa00245fd9abbeef593d87f37600245fd9abbeef593d87f3745416bed214a4221ca3f94d0a5416bed214a4221ca3f94d0a3229337dcca8be76bf49e2f43229337dcca8be76bf49e2f46b165525f10ef676d47fbb976b165525f10ef676d47fbb9730734cba535f4c7c51eddc45b0734cba535f4c7c51eddc4582db0dabfbb799f72b095bd822db0dabfbb799f72b095bd821be4a8b8b5ac890b18d1fa1a1be4a8b8b5ac890b18d1fa1a54962ab9d0d88f1a1f176ff4d4962ab9d0d88f1a1f176ff49910154a053fa914eec79d765910154a053fa914eec79d765362d9b7ed84ccd02723a3f2d362d9b7ed84ccd02723a3f2c307bbfd8853ddc0cd5b207294f8da5934f78d389bcbf8b1e2956c366b888bfec59c9fa37a956c366b888bfec59c9fa3780b105c04a02baf2c39847d000b105c04a02baf2c39847d005f399217d5cf0d06ab5b644a5f399217d5cf0d06ab5b644a77392e008625eac56a15e34b77392e008625eac56a15e34b
private def w11 : Nat := 0x3c935bce93152c679aac28aebc935bce93152c679aac28ae9e49ade7498a9633cd5614575e49ade7498a9633cd5614574de80492bdc1c7cdd77629130de80492bdc1c7cdd7762913067da1e8246d51c466aae59b0e7da1e8246d51c466aae59b0b11839a5fc21e704c01d8fc6711839a5fc21e704c01d8fc65956384e35a33a1163e575bb9956384e35a33a1163e575bb868bf4cbd76362009bff2a2fc68bf4cbd76362009bff2a2fc495e51b14e40a680afef3511495e51b14e40a680afef351124af28d8a720534057f79a88a4af28d8a720534057f79a8886db32d8456cda6a14d124d6a6db32d8456cda6a14d124d6ae5bee677e7ac5e353f616b38e5bee677e7ac5e353f616b383599e5ead4f16b48910ae56cb599e5ead4f16b48910ae56c87d60392659f5437579451ef47d60392659f5437579451ef43d82189653a435a67d61a5f43d82189653a435a67d61a5f4056ca8a6accade2e0f41e392056ca8a6accade2e0f41e39202b6545356656f1707a0f1c902b6545356656f1707a0f1c9009547a9de6cc0fa1e068742809547a9de6cc0fa1e0687428dcfd67dcd973fb7c759a4c1adcfd67dcd973fb7c759a4c1a0733442e6ce255ebda2302db0733442e6ce255ebda2302db5ab3895bbdb5a184fddf42515ab3895bbdb5a184fddf42513d557f7d3d1f41a913603d4b3d557f7d3d1f41a913603d4b1052900c6d7134b6a20a68a67052900c6d7134b6a20a68a665198154ff8f73e73a64cba545198154ff8f73e73a64cba544d4cd96734ab064d51dcad1dcd4cd96734ab064d51dcad1d9c1bce1d205cef11d166d9c6dc1bce1d205cef11d166d9c6cc79e3f5acffe7af084712d8cc79e3f5acffe7af084712d8c92f25f0e2dc927f2e2d23bc392f25f0e2dc927f2e2d23bc309b583213c1a87b9edf9d23a09b583213c1a87b9edf9d23a3c67bb9250b20961dd7415e1fc67bb9250b20961dd7415e1d53e4648f4a823fcc6095bf9b53e4648f4a823fcc6095bf9a116c89d892e095b30c108994116c89d892e095b30c10899428dee008f4fc3345d6db083428dee008f4fc3345d6db0834239a0f7ce0cd1c589859a28c239a0f7ce0cd1c589859a28c1a2c91df776c05b1f48c24c6da2c91df776c05b1f48c24c6c40d78903f3b91c59b59e143e50afeb4b56434569ae80cb8e503eac2c3bd818059d854948503eac2c3bd818059d8549480a5a7de7b0e833a2f441bc70ca5a7de7b0e833a2f441bc70da8507729bcd93e30474df6f9a8507729bcd93e30474df6f8023d6b42ed2851e786ba9f10023d6b42ed2851e786ba9f10
private def w12 : Nat := 0x337f8d013caac62c656b2ad6337f8d013caac62c656b2ad619bfc6809e55631632b5956b19bfc6809e55631632b5956b0a21d8623c06efc077834b45ca21d8623c06efc077834b45c736b8dca2511329241524ad4736b8dca2511329241524ad42232b61fa2412019430cd6156232b61fa2412019430cd6155dbb8d19b1399f722fb922701dbb8d19b1399f722fb922700923815e581e8c745e19e4d92923815e581e8c745e19e4d92551b171552bab896c4277c89551b171552bab896c4277c890a6d3746b07d33c18544825dca6d3746b07d33c18544825dd2d175982b8207ca5652f918f2d175982b8207ca5652f918e017377b376526bdb88c8b736017377b376526bdb88c8b7361f3f82389f01de50a9256a479f3f82389f01de50a9256a47b08db5336e2e6738cc0e135cf08db5336e2e6738cc0e135ccb72c482d5c04b3985621b5b4b72c482d5c04b3985621b5b43ed6d18ca92eb720c21d8f243ed6d18ca92eb720c21d8f241f6b68c654975b90610ec7921f6b68c654975b90610ec792328207538ce654740448dce0328207538ce654740448dce011697a67844c82c0bf3cc04b91697a67844c82c0bf3cc04b83304282fa87620f016573ed03304282fa87620f016573ed05eed757eb5404960e439c2ffdeed757eb5404960e439c2ffa2f8cc05c97a7030842ebeba62f8cc05c97a7030842ebeba42f85b09e1048538dbb106c7a2f85b09e1048538dbb106c7a9e96546e428868e880b497699e96546e428868e880b497690dbd3d08b50f0b1469e396470dbd3d08b50f0b1469e39647396b530d6901b6725bafe07cb96b530d6901b6725bafe07c8d1b5fcf1ba92c1df4ad4bf06d1b5fcf1ba92c1df4ad4bf06250c32c028b2c9dfe453f1dd250c32c028b2c9dfe453f1dd735e960753e0b74ad14be8fa735e960753e0b74ad14be8fa036aa9b73dc595e0600c02d1036aa9b73dc595e0600c02d10096e792fce013adb664f9a8a096e792fce013adb664f9a8a51646e76a7d7ebba1e65d8ad51646e76a7d7ebba1e65d8ad6f53692c8c61c8b91bce2560ef53692c8c61c8b91bce256099cdc21ce44f749bfc647fc599cdc21ce44f749bfc647fc58f1f006259f8845901551ea7cf1f006259f8845901551ea7c01b299e34805f481f5e648e7e1cd5e5dbf3d6a4b833c821d429983ad12e20f6f8ad0f230429983ad12e20f6f8ad0f2302b9829963c941128bafd322a2b9829963c941128bafd322a1f0cf5fcb367945b27581711ff0cf5fcb367945b27581711e2163dbb31c4d7d62b3f442592163dbb31c4d7d62b3f44259
private def w13 : Nat := 0x2a0c03988d5f25fd835050ff2a0c03988d5f25fd835050ff150601cc46af92fec1a8287f950601cc46af92fec1a8287f8aef7ed30c97cbeb45030b83eaef7ed30c97cbeb45030b83e0eba58b979c911453d4838e10eba58b979c911453d4838e11eae88cfa4203a307b9384dedeae88cfa4203a307b9384dec5a377e6d703ae2528eb0fde65a377e6d703ae2528eb0fde646a033a8902de2ec9d36a27946a033a8902de2ec9d36a2795dcef086aee854eb2c5de9b15dcef086aee854eb2c5de9b103aaaf23fb0f8e790e055a9443aaaf23fb0f8e790e055a944fe3215cfde3cd46db5ff615afe3215cfde3cd46db5ff615a4d05378255308b64672d50744d05378255308b64672d507464a1b7b5c5a2576634ca7e2fe4a1b7b5c5a2576634ca7e2fb2ebbd2197590b5e7c90d48c32ebbd2197590b5e7c90d48c18047ee5fcb28f2ce4630300f8047ee5fcb28f2ce4630300eebf4c69ccdef6219c3d1edbeebf4c69ccdef6219c3d1edbe75fa634e66f7b10ce1e8f6df75fa634e66f7b10ce1e8f6df338e548292208b17d98cde73738e548292208b17d98cde735ed7bcd4fa57e5bd397a6ae7bed7bcd4fa57e5bd397a6ae7a71eed40621c7103d490c04d171eed40621c7103d490c04d171aae2dcd4bc124e6f3dfb0171aae2dcd4bc124e6f3dfb01356a79afe338bcb0a1821140356a79afe338bcb0a18211400d4a93d11a93c996a7c324530d4a93d11a93c996a7c324530e9bb1139e707eae0a95af576e9bb1139e707eae0a95af576032f11ab8061411c5ae5bee5032f11ab8061411c5ae5bee5100e59b5a5fbe8c0537962c5500e59b5a5fbe8c0537962c540e24545b2f768c37fded83900e24545b2f768c37fded83904a645e1dad72e986f3e127dc4a645e1dad72e986f3e127dc7d3885e0279ce2eeaf4467197d3885e0279ce2eeaf446719232e5f96ecb158a739bdfc49632e5f96ecb158a739bdfc4941a74e95cfe16d0420c0f6f161a74e95cfe16d0420c0f6f1610ff716c20ad53940b35cae710ff716c20ad53940b35cae70a7df08640fbe250882efdbc8a7df08640fbe250882efdbcaa02f62458c8a377da94b0572a02f62458c8a377da94b0570368dfd5155ee2bcba0e30a9a368dfd5155ee2bcba0e30a9a733cdbcf4f1f7620a7dd834b8873ad03c4920b3d673029850b9a222691054f617a765ad68b9a222691054f617a765ad680a95707abaad2cd557800ed00a95707abaad2cd557800ed06ae049a7bc82bbac7636344e6ae049a7bc82bbac7636344e0c99b3a963362634eddb57b60c99b3a963362634eddb57b6
private def w14 : Nat := 0x37d42292a6d5f6f40514691977d42292a6d5f6f4051469195bea1149536afb7a028a348cbbea1149536afb7a028a348caa24edd649f1b338977457bb4a24edd649f1b338977457bb431fd036e0a31ed468fef2b5431fd036e0a31ed468fef2b542647d3485d10b36d989871f02647d3485d10b36d989871f0136ddf016304035eed966964d36ddf016304035eed966964c4afe31c3c66673908e0ffd724afe31c3c66673908e0ffd72376388b1af1ecd5fe99d587eb76388b1af1ecd5fe99d587ea9ebf438460feac2c81bdd13a9ebf438460feac2c81bdd139106ac042cbf97000b6611b3d106ac042cbf97000b6611b3c010f09a2996574778b0a16d4010f09a2996574778b0a16d40984742be1880aa0f4c1362a8984742be1880aa0f4c1362ab450c66b16a6148584cb3c2b7450c66b16a6148584cb3c2b53453b9515e6b09d86b69f86b3453b9515e6b09d86b69f86afd2e75a0944492514c820ddefd2e75a0944492514c820dde7e973ad04a224928a64106ef7e973ad04a224928a64106ef31bcd6bc12ff19fd9575690cb1bcd6bc12ff19fd9575690c9b81e4765c3dd48c8d3430721b81e4765c3dd48c8d3430720edd0aed42d28df3e2f18c02eedd0aed42d28df3e2f18c02e79e1ac2f2b01e6839761a67bf9e1ac2f2b01e6839761a67bb4685eff92db32f5ca373afd34685eff92db32f5ca373afd19ad7b9b41dd2e7218de6552d9ad7b9b41dd2e7218de6552c52a76735af262e05b38c0c3d52a76735af262e05b38c0c3d08399b482a19437f31929ab888399b482a19437f31929ab8ae73497df1b2399a116d3624ae73497df1b2399a116d362487783f6e7c8e88593c8eaa17a7783f6e7c8e88593c8eaa17a41f91952c516a186a3114d6441f91952c516a186a3114d6458019547cf3249392b3967a558019547cf3249392b3967a507512d5144006812bcf93a2287512d5144006812bcf93a22854107b7cf14030b4fcdb71ba54107b7cf14030b4fcdb71ba914edab245fbfa30b57f1f9f914edab245fbfa30b57f1f9f3b34806aaccb7fb811a17fb63b34806aaccb7fb811a17fb6316c2d2324a52c995cb9046fb16c2d2324a52c995cb9046f825bf7b48cc91f6364d56c6f825bf7b48cc91f6364d56c6f8a500d5022273aa1d3b4f4d8381385c5c3c19ce2dc2d0be5232cde79eda4c6bea232c68d932cde79eda4c6bea232c68d92cbe33f1dd059aabe9ce82b56cbe33f1dd059aabe9ce82b550c5983481e6267c152b872d10c5983481e6267c152b872d0bc3b74c1dd43c323da4d66dbbc3b74c1dd43c323da4d66db
private def w15 : Nat := 0x2c4754dca7ec688efa10c7552c4754dca7ec688efa10c7551623aa6e53f634477d0863aa9623aa6e53f634477d0863aa8f50eb39ab4a7dfff97827231f50eb39ab4a7dfff978272311d2e16c6d3b5ad388201c02a1d2e16c6d3b5ad388201c02a2b87e770f7afccf56472dcff2b87e770f7afccf56472dcff059c6acf78c957d965e1eec9c59c6acf78c957d965e1eec9c78f6a34e718e7c208ad4c68678f6a34e718e7c208ad4c6865566475fcb3ff7304937a40bd566475fcb3ff7304937a40baebd0e9e6df44ea16615b173eebd0e9e6df44ea16615b173d36796524ff7de7086c39b9c936796524ff7de7086c39b9c806cb0548e853371c888f9d9106cb0548e853371c888f9d9171bc8183a620311fd773dd45f1bc8183a620311fd773dd459916ddcbbdfcdb9b14b8cfbed916ddcbbdfcdb9b14b8cfbec3ca3e3b671d01cb36a317c2a3ca3e3b671d01cb36a317c2a6af46c6093581c9775f26f776af46c6093581c9775f26f77357a363049ac0e4bbaf937bbb57a363049ac0e4bbaf937bbb40bbd5d278598c5cd662627b40bbd5d278598c5cd6626278894fee69fb59bdb763a2e162894fee69fb59bdb763a2e1622baa7c0d6c5eb3f0065de2b999d8139a628cc7402a79ff944afbcb78ebb3f8ae2cc216554afbcb78ebb3f8ae2cc2165514a4ae426b086966fc319c2814a4ae426b086966fc319c281506b42bb52c654525c4181b1506b42bb52c654525c4181b0b9f84432d8086031b6542052b9f84432d8086031b6542052581bd1c068336e2460a541eed81bd1c068336e2460a541eead99e5c90961b3a0ce3b29892d99e5c90961b3a0ce3b29891e7592570d6ab5a160d0021dbe7592570d6ab5a160d0021da8c5afc6a7929285cac42e98f8c5afc6a7929285cac42e98f6cee6d1aaf2bb47ef2b19a5fecee6d1aaf2bb47ef2b19a5f8f9c4e4958de1b217b05cc4f4f9c4e4958de1b217b05cc4f5f651c16eea0c7f47db6791cbf651c16eea0c7f47db6791ca52c686c2cff02e46efd8822352c686c2cff02e46efd882233bd26b12b251d76e5a2302683bd26b12b251d76e5a230268009c40baee83fdbc96c2fbe4c09c40baee83fdbc96c2fbe4df2fc3f9c2bf1063969f46b1df2fc3f9c2bf1063969f46b1c2a0376c63c44a02e2af7bcf4a9e914869e73d0974a14755443f5c3991a59f91058d57c8343f5c3991a59f91058d57c8323cbb65661e4ec25ffa9381b23cbb65661e4ec25ffa9381b1abbe77c17d182c826cd71515abbe77c17d182c826cd71514c4e79bc903fdef153fcfb3fac4e79bc903fdef153fcfb3fa
private def w16 : Nat := 0x17c224ade90dfd4d1ef4fb4fd7c224ade90dfd4d1ef4fb4fcbe11256f486fea68f7a7da7ebe11256f486fea68f7a7da7eab779fd91c36cc02b3635908ab779fd91c36cc02b363590879927482ee495112ab5973d579927482ee495112ab5973d53c612482af4c746948a7b8c57c612482af4c746948a7b8c54e09f12ce628ec8523e813844e09f12ce628ec8523e813844225bbe1520eae6d533354f73225bbe1520eae6d533354f735b8a410b16ce8041d85dabc9db8a410b16ce8041d85dabc9b774245069933fddba7af07ef774245069933fddba7af07ed337563651426a5afc22fb17b337563651426a5afc22fb17a4c413aabc98fb71922816c334c413aabc98fb71922816c33132c937c5cdaedb44621370b932c937c5cdaedb44621370b94fb4270bcfe4addd9c4c31b14fb4270bcfe4addd9c4c31b05d38a54d8694e381dced7fea5d38a54d8694e381dced7fea07ab21e6a1d5b242d502b22e07ab21e6a1d5b242d502b22e03d590f350ead9216a81591703d590f350ead9216a8159170a229a1afa09a5d25d6f802cca229a1afa09a5d25d6f802cca7ae02935c20d5073629ea0ea7ae02935c20d5073629ea0ecba75151da8badad319eacce4e4a86cfd94116841d423a2c63ddc54a8450f34223eef369e3ddc54a8450f34223eef369a44c969abfa2e6555cf6c829a44c969abfa2e6555cf6c82993017b242043ec0947ba818753017b242043ec0947ba8187458bc2033b76e0fbdfd36b2e158bc2033b76e0fbdfd36b2e12cfd0e95a5448ba1e61a7fee2cfd0e95a5448ba1e61a7fee0ce844a8d92c989254d19b89cce844a8d92c989254d19b89d1e7ad37b073c0b9ede6194c11e7ad37b073c0b9ede6194c047961134967bfb2c96a62b2647961134967bfb2c96a62b2601ca346e71348be6603a5c4381ca346e71348be6603a5c43ba40c708d7ab2abd9a167fdc3a40c708d7ab2abd9a167fdc0c91acfb39d6b8f949b150d32c91acfb39d6b8f949b150d323be692913fb94aa215467d803be692913fb94aa215467d803159f460d2ac55b818fd40c5b159f460d2ac55b818fd40c5bb5b8f1a89cbda71d611c3ed7b5b8f1a89cbda71d611c3ed47a272329cb0f50b71a43100e7a272329cb0f50b71a43100e439fb83111a454fb5749b1b29b1c15942b7368e6c7ed7a1942b55827f7372eb733a3bf54c2b55827f7372eb733a3bf54801cee8d4831f338e810efaac01cee8d4831f338e810efaac8ab5a8411f973f47560b3a328ab5a8411f973f47560b3a32a6c7ecb3fe3639e889af1a65a6c7ecb3fe3639e889af1a65
private def w17 : Nat := 0xa4e3fba661b777929dbc88dca4e3fba661b777929dbc88dc5271fdd330dbbbc94ede446e5271fdd330dbbbc94ede446e3cc25fed0345e11891795d8a3cc25fed0345e11891795d8a4546dccbc845351916a48742c546dccbc845351916a48742a41e57231297fb1091241609641e57231297fb1091241609521ce2b4cc7ab67ebfe898b1d21ce2b4cc7ab67ebfe898b1cdf171ed3fe769f37f1aa6981df171ed3fe769f37f1aa698122b3c5480c744d1703c7270822b3c5480c744d1703c7270826764b7e958aa3d2bc34a7aae6764b7e958aa3d2bc34a7aace104a14f3121db4df4efa1fee104a14f3121db4df4efa1fee3e10efe2a3c4ff9c92318f0e3e10efe2a3c4ff9c92318f04828b3e34d1a38ba53817c194828b3e34d1a38ba53817c1921277cdd155915c21fac8e9961277cdd155915c21fac8e994bd7ee97d88fd7095fa77d712bd7ee97d88fd7095fa77d71266d77229504ea4c8370967e266d77229504ea4c8370967e2336bb914a82752641b84b3f1336bb914a82752641b84b3f10b0da1bdcf11f138df95a5754b0da1bdcf11f138df95a5754a2dce22bf3f5dce8dbe01564a2dce22bf3f5dce8dbe015641995e62331db57f63caa32528aff42624c62e2e52c56a2e96e8264c5d878bf74b456d0b6ee8264c5d878bf74b456d0b6bc6e5f0499927470e62d05317c6e5f0499927470e62d053158c74c5fbda283f8338060f1f8c74c5fbda283f8338060f1e9a8fcd6b8ec0ae903b3c98849a8fcd6b8ec0ae903b3c9884547a347f9392090f234eea4fd47a347f9392090f234eea4f9eb6ae74f2aa655c1d3159b09eb6ae74f2aa655c1d3159b09cd09e46ae10efaa0d3b76291cd09e46ae10efaa0d3b762906a32f6c34f15053593e6c2846a32f6c34f15053593e6c28402269f6feaf9f31a8e670fb182269f6feaf9f31a8e670fb19f499cda5f946eb0541fd31a9f499cda5f946eb0541fd31a8ff5553eed627e8704237845aff5553eed627e8704237845a4eaa932fb6c2d3f418f57f3c4eaa932fb6c2d3f418f57f3c575656fc4fabb8e10fed868fd75656fc4fabb8e10fed868f93ff84a827b362eef9f26abf13ff84a827b362eef9f26abf081fcdfbd5eea1951ac23723681fcdfbd5eea1951ac2372368674b3c7ec43460cf5ed1a6949acaa3d31e69af72ac1a1d9578b892b874aa49fe1282e21578b892b874aa49fe1282e211610b3ce871ed983f7ff3efa1610b3ce871ed983f7ff3efa0dc5f86981b630ff514af66d4dc5f86981b630ff514af66d40c94ea985a6c823e4d57d22a0c94ea985a6c823e4d57d22a
private def w18 : Nat := 0x221564c3015f7c9c1d562582a21564c3015f7c9c1d562582910ab26180afbe4e0eab12c1510ab26180afbe4e0eab12c14bf251894a98782d68e62a6b9bf251894a98782d68e62a6b92ca317b268b1aac3949e2190aca317b268b1aac3949e219098f895c75e2b9c7694a0f33418f895c75e2b9c7694a0f334054a18f826d0615e733ae464854a18f826d0615e733ae4648f99ba82943043b0780f96bc2f99ba82943043b0780f96bc200bff7bc50caca57c52c481b00bff7bc50caca57c52c481b129788c9ff5c629e8ba36f9e929788c9ff5c629e8ba36f9e8f63cfa9b4d82d639b4a180e4f63cfa9b4d82d639b4a180e40a3e72a2c044c88fd6559e270a3e72a2c044c88fd6559e2738b7ad70beb919604641408138b7ad70beb91960464140812be157ee652785c1f48ba5fb2be157ee652785c1f48ba5fb0bb31448f04f260603a3025b0bb31448f04f260603a3025b041d80d79d1fd28f926112c9f41d80d79d1fd28f926112c9f20ec06bce8fe947c9308964fa0ec06bce8fe947c9308964faa0d35c4b2b551115aaccc6d2a0d35c4b2b551115aaccc6d141b383b2ad0ed37874bf6ae741b383b2ad0ed37874bf6ae6bf4de519964e5101a258bfdc446e14049cabf8ea58fd6da637d1a0419644fc8d7ade87d2b7d1a0419644fc8d7ade87d294f7842ed143981329a563b5d4f7842ed143981329a563b5deb5f31cd9be0a6e47c2c2fb7eb5f31cd9be0a6e47c2c2fb66bd582dfc1e9499d29ae88046bd582dfc1e9499d29ae88040720a6b01b06b5919272d6c38720a6b01b06b5919272d6c396492255596d6ba6de3c234d96492255596d6ba6de3c234d837485583f6687c32f3d9238037485583f6687c32f3d9238025693908023a7463e5a88bfa25693908023a7463e5a88bfa135d3c90434da0cb92be2822135d3c90434da0cb92be282231fa5ab333254194f398501ab1fa5ab333254194f398501a9db88336cf59b5473a67d1f1bdb88336cf59b5473a67d1f1af855c46c051ed6ee7727a0b8f855c46c051ed6ee7727a0b80831f537a2fd1485605be2068831f537a2fd1485605be20696fdfa311c13397248df1fca56fdfa311c13397248df1fca508c24ec9f25abfd0d950c39d08c24ec9f25abfd0d950c39cdc322a1685f121ce0bbe31c627a040494a33eb8a1191fcfd2576b1234d236c0cc26700cba576b1234d236c0cc26700cba810a8b16f1b80c9fb02e6432810a8b16f1b80c9fb02e6430bc28e51ed16bc98aca7d9782bc28e51ed16bc98aca7d9782f4a59c5fc4ea7625230a0ec5f4a59c5fc4ea7625230a0ec5
private def w19 : Nat := 0x4a4acbefa5d8c56737c902584a4acbefa5d8c56737c90258252565f7d2ec62b39be4812c252565f7d2ec62b39be4812c894ac4ec114445c014c5ddef894ac4ec114445c014c5ddef19fedaa163289eda110201a499fedaa163289eda110201a49d828cd3de0b7790167b3a545d828cd3de0b7790167b3a54511f28917b6a875985d84863511f28917b6a875985d848634de50c36287cac8b8c79f0f12de50c36287cac8b8c79f0f125c33486e89eebb50bd8b5bd5dc33486e89eebb50bd8b5bd5bf796bb9a1db1c8ee59d7da17f796bb9a1db1c8ee59d7da1540c97a89e4bed450cd06e3d540c97a89e4bed450cd06e3d430f79033b85b3bd92bc7dae230f79033b85b3bd92bc7dae24c4d0e315449b5886bae6149cc4d0e315449b5886bae6149b92ca428e007c7f64fb82d60f92ca428e007c7f64fb82d60d0ca4100b860068876590e9c90ca4100b860068876590e9c8605b8c1605227951248616a0605b8c1605227951248616a021a4d18926528fca9b08bfa4a1a4d18926528fca9b08bfa4acdc4875babcdb9e28a76a1f2cdc4875babcdb9e28a76a1f0dd3775ca613a373a8097ff00dd3775ca613a373a8097ff00d90e796978bcb3d3483b840dae6092b07d0bb4c8bd85986f0ea736288cec9d888fc719450ea736288cec9d888fc71945063c16316e4140090e26575a063c16316e4140090e26575a12f08b18a7b560146927ef29f2f08b18a7b560146927ef29ed681fd372d8d00a6b63e127ed681fd372d8d00a6b63e127e52c2fddc9ccde927f58bd081d2c2fddc9ccde927f58bd081bc72e9c2218db6962c5684effc72e9c2218db6962c5684efdecca6107d99090efd28aabc7ecca6107d99090efd28aabc62147a6ce32e2b63b995002e42147a6ce32e2b63b995002e43285e59d31aec3f6eb61c9ebb285e59d31aec3f6eb61c9eb877816cbbf6c3c37c1e120ae477816cbbf6c3c37c1e120ae4198a4ccdd82f7317a058a5aa198a4ccdd82f7317a058a5aaf11b44d45fe921a23fb19b86f11b44d45fe921a23fb19b86580b0c8df8ef99359b6f5f17d80b0c8df8ef99359b6f5f17b41c86e28477747b25cca6b5741c86e28477747b25cca6b556ddcb641a34bee6e0f0ad7016ddcb641a34bee6e0f0ad7002b031da7947095f2844992cadf8eaeda36e721ef9a6d6377648fc42a6c573c74aafe9536e48fc42a6c573c74aafe95369860b963cd90e5c058e137555860b963cd90e5c058e13755560c6f3b0d3e24231f83e26eb60c6f3b0d3e24231f83e26eaa7bddc8a9c3bf386c3d56080a7bddc8a9c3bf386c3d56080
private def w20 : Nat := 0x2d3712785fb85b7b7e346e182d3712785fb85b7b7e346e18169b893c2fdc2dbdbf1a370c169b893c2fdc2dbdbf1a370c0ab9e2f93dfff8fcdb10596b6ab9e2f93dfff8fcdb10596b62e3807cb123445a451164bc1ae3807cb123445a451164bc187465e60806a1a601bd46d8947465e60806a1a601bd46d8948621accc45d54a6047426c148621accc45d54a6047426c14d91d68624b03c2040c895490d91d68624b03c2040c895490030c08150f06e371e8b4f101030c08150f06e371e8b4f10136ba16852ff605ac3445b07c76ba16852ff605ac3445b07c556fbef83e0a0a7ebe264ef5b56fbef83e0a0a7ebe264ef5a045181c703b5298eeaf01350045181c703b5298eeaf013504ecffeadfde2eaee1b0e7fe5cecffeadfde2eaee1b0e7fe58900c48e5046cf7bbb41d0344900c48e5046cf7bbb41d03443acca11d1dc675b8a8bd25b43acca11d1dc675b8a8bd25b44bfe7107bb996e461c9073344bfe7107bb996e461c90733456448d314c7bce8bab95460556448d314c7bce8bab954605055336abbaf8738473c4a893c55336abbaf8738473c4a893d54621dd4e0d93f8aad6e604d54621dd4e0d93f8aad6e604c4026e656a6165afd4d5d5e32e9ac6da8e209ab263b0d9350249fdddb56f9bf0737ed38aea49fdddb56f9bf0737ed38aeb971b65b87c5de4ca44f96d13971b65b87c5de4ca44f96d11e373a835cce7423b7a97c525e373a835cce7423b7a97c524a045b62561c3f82112c98042a045b62561c3f82112c980425bd5050b96889a8fdc43a9025bd5050b96889a8fdc43a90205f7dff17a48f74ee741213c05f7dff17a48f74ee741213c1efd1d984b06cc5946c2749c5efd1d984b06cc5946c2749c4ef4173dae0f1e92153c7bacdef4173dae0f1e92153c7bacd0ee2c7c0dc6444a9a892cca20ee2c7c0dc6444a9a892cca2198d1f4d4a146dd123e35796d98d1f4d4a146dd123e35796ce01f0898b06056f62578e704e01f0898b06056f62578e704da7569acff08f67ad4412d04da7569acff08f67ad4412d045d65a2ffd68c430045177be5dd65a2ffd68c430045177be5999af5bc3c11b7ff4bc39dd3d99af5bc3c11b7ff4bc39dd3d394c39799d6b765337264aa7394c39799d6b765337264aa6ffb7ec50e317b983586f357937ee8d275d1e7e4638c0189434b03c3dd40b63cda06a537e34b03c3dd40b63cda06a537e3e9feb06323fa36a2502f0eb3e9feb06323fa36a2502f0eb0f1e77ea3165adc497b69a0cef1e77ea3165adc497b69a0cec68b6b5e6e9bae4312506d6ac68b6b5e6e9bae4312506d6a
private def w21 : Nat := 0x2a965735567f9b2f1f7ac646ea965735567f9b2f1f7ac646d54b2b9aab3fcd978fbd6323754b2b9aab3fcd978fbd6323693fbea0b42db3aee5776ae5293fbea0b42db3aee5776ae523aa23a735a1e1b7de97314c33aa23a735a1e1b7de97314c3390801df9d618a6b8e76e4d7790801df9d618a6b8e76e4d745da8970ff22e8bdb349f2bae5da8970ff22e8bdb349f2baebec368ba19b71fe8704a7f24bec368ba19b71fe8704a7f246ee4cf767fdc0b145bea1c8f6ee4cf767fdc0b145bea1c8f39b51b855ba35edc5ec4157f79b51b855ba35edc5ec4157f5931c7619667414a05e2412d9931c7619667414a05e2412d8bf186fd8c76cf19a7078d3e9bf186fd8c76cf19a7078d3e920e0f3e48599094e9ceceecb20e0f3e48599094e9ceceecb21d45d31d59cc638d18abc6661d45d31d59cc638d18abc664076a2adff5450d87abfcc166076a2adff5450d87abfcc166ff04d14bddcfb8e9954564f8ff04d14bddcfb8e9954564f83e341f28df106810665211463e341f28df1068106652114606261626e3a00f6ee3db33bec6261626e3a00f6ee3db33bec75e9fe63fbcc31a4e0d18aae75e9fe63fbcc31a4e0d18aaef629160572898abc7daf66fa6d291d2d996232892caba9e1162fc8c680f282fb1da828d2962fc8c680f282fb1da828d283b4063e908577628549306483b4063e908577628549306484c0aac65014feec7f397fc6e4c0aac65014feec7f397fc6eb120c177e6374135a18138abb120c177e6374135a18138ab445d2f4e1342b0f8556a295f445d2f4e1342b0f8556a295f30a336291feb621bf38f3da830a336291feb621bf38f3da80741e664c493b2f8bb76ae8d8741e664c493b2f8bb76ae8d893d3bc257ea384e66c5a330e93d3bc257ea384e66c5a330e63801ffc4ffcef483bd94e3d63801ffc4ffcef483bd94e3d04d23e89db17f789a1277da284d23e89db17f789a1277da28177e62ece6cfcbba3dcdafec177e62ece6cfcbba3dcdafec1eb27afbeff5348f11fa26651eb27afbeff5348f11fa26650a51841926de76e234e8b0828a51841926de76e234e8b082af8f1832f62574857809fe1caf8f1832f62574857809fe1c91a3e7acb25549d120da72ead1a3e7acb25549d120da72eacdbc902594ae3b34e10039447f8e0a8d0061dbc9f1da1a4587087d44e8b15e85ce862f53d7087d44e8b15e85ce862f53d3fbcfaa7bb9c010167eae513ffbcfaa7bb9c010167eae513dde0774c23b4712d5dc3f8f35de0774c23b4712d5dc3f8f343c22148cba73cdf2d921c8723c22148cba73cdf2d921c872
private def w22 : Nat := 0x859439d48b00e3fa55e61c08859439d48b00e3fa55e61c0842ca1cea458071fd2af30e0442ca1cea458071fd2af30e04ed6f9f53769ea260cc631f0bed6f9f53769ea260cc631f0b5b535ae7ac2e837eb239ccb2db535ae7ac2e837eb239ccb28aa2e4500b9e365babd053200aa2e4500b9e365babd053200781576520898b727104b7ee2781576520898b727104b7ee2a416dc52ce1b642677e18901a416dc52ce1b642677e18901091e722f4fbef7ac5676a6c5891e722f4fbef7ac5676a6c581f92efd3b02b747a915ff1d01f92efd3b02b747a915ff1d127cbbe954db55c23743fc58727cbbe954db55c23743fc5864e7078e0ace964061c0580714e7078e0ace964061c0580711feebad77af49dca86e24bfc1feebad77af49dca86e24bfc34d68a47d848e2ac92ac756874d68a47d848e2ac92ac75685ef601b575d8e0897d28b6ec7ef601b575d8e0897d28b6ec61c0b1e5f837736d54c35182d1c0b1e5f837736d54c35182d75133bed10c1f045c253f35075133bed10c1f045c253f3500b04ad72e6cf93108aa2b9fa0b04ad72e6cf93108aa2b9fa10284aa3bae1a5eee8f4b27770284aa3bae1a5eee8f4b2776f45d9aee914d8681d390f68dd5c8434f39de420733a6fd763b6dcb01146552c8df2daefcbb6dcb01146552c8df2daefc8c3c82919168fe247d0355618c3c82919168fe247d035561806404d09fc69b9c08b09de0406404d09fc69b9c08b09de044d7e12a79b7ab35d987b4f7b4d7e12a79b7ab35d987b4f7b1788970dc854a34d518eb6cc9788970dc854a34d518eb6ccb94bbb875dbb464407614d85b94bbb875dbb464407614d858ffd896594c9c6427e5bcc0a4ffd896594c9c6427e5bcc0a451901192fb967ef1d095921f51901192fb967ef1d095921f35de57430ffce6921bbf2078b5de57430ffce6921bbf2078873c8debd5429ebd9a518ba8473c8debd5429ebd9a518ba8501b8c5a662f58d5ca45862e701b8c5a662f58d5ca45862e6a65c9fee85775d1c47620e1ba65c9fee85775d1c47620e1b4609cbd79073429e03c3a940c609cbd79073429e03c3a940b6008a31325a674cc1a3112a36008a31325a674cc1a3112a02a73ee05b3b233ea235e31fe2a73ee05b3b233ea235e31fe88792e5fa01aba13962d1e4b750c86a9a4918e9bb7e049e4034fca9f75ae6339a2caf5ae834fca9f75ae6339a2caf5ae9f1bca6132dfe352ae98395bdf1bca6132dfe352ae98395bcf48f7daee4e80b9a35a57d38f48f7daee4e80b9a35a57d385470fbcc1b970b74b8943c675470fbcc1b970b74b8943c67
private def w23 : Nat := 0x819aa8d7e0c4a9a198ed5470819aa8d7e0c4a9a198ed547040cd546bf06254d0cc76aa3840cd546bf06254d0cc76aa38893cfce2c53b2153ef3f5416893cfce2c53b2153ef3f5416690b818afdf865bcbc9a5b73690b818afdf865bcbc9a5b732a6fe1b1f3ce23ead56f80eeaa6fe1b1f3ce23ead56f80ee990bfc0cc990e4925b40ffe9390bfc0cc990e4925b40ffe92b36117c416b55e811afa4225b36117c416b55e811afa42252d842dfdab4f0e71961ae0682d842dfdab4f0e71961ae0681d854174f7749e62e64ec622dd854174f7749e62e64ec622d76ee1346374bf2506df60af776ee1346374bf2506df60af6a36de5aa3b29fa7b3d1e7f54a36de5aa3b29fa7b3d1e7f546f1e86be64658e4da6eaab37ef1e86be64658e4da6eaab3785afa2866f665b78cd8737d185afa2866f665b78cd8737d187574939db40bd2c3a3c204507574939db40bd2c3a3c20450658fb43e2df35917a7540d71658fb43e2df35917a7540d7136e9eb2b0f90d1a16658c1c036e9eb2b0f90d1a16658c1c007799e3fde7ec4f4717f32c387799e3fde7ec4f4717f32c393c1e83287eabdd1caea35a973c1e83287eabdd1caea35a96a3971daeb587ff196c3cc8a4eb44c105e4ee25f4821b99990eff6eafb9ead9a10470aeba0eff6eafb9ead9a10470aeba2c41a939ec2f0ee48defb7132c41a939ec2f0ee48defb7130d510b861c16f2e4d5dc3f07ed510b861c16f2e4d5dc3f07e51a8ddb978f40bdcfe4d22a251a8ddb978f40bdcfe4d22a23510a06ae59c406cec537bd33510a06ae59c406cec537bd324069a9081967349d84459e0e4069a9081967349d84459e0ceb2004b7aa839178e37d5a6eeb2004b7aa839178e37d5a6e8ae81e4322ab47c0c0a059fb8ae81e4322ab47c0c0a059fb5ee9ec64d77d8b00cc991c855ee9ec64d77d8b00cc991c850c6acc2a78430883f29ca06e8c6acc2a78430883f29ca06e95e1252cfcedaaa6d4cbb34e95e1252cfcedaaa6d4cbb34e83f52f188973c6712544f6f963f52f188973c6712544f6f9601de22fb4cbb031acbc0f01181de22fb4cbb031acbc0f011a3e95a486c856a698e5d0b4623e95a486c856a698e5d0b46009e7f95244723fb438b7eb9c09e7f95244723fb438b7eb9c33ed5cabffb8a001c47f0924f68979de301c19d5b326d8f25afa7649d1993dd6b6780770dafa7649d1993dd6b67807709437d68215cbd272ce2a10ac1437d68215cbd272ce2a10ac0a457130614250bfe289484fca457130614250bfe289484fc819692cf0d067dc4bb326d17819692cf0d067dc4bb326d17
private def w24 : Nat := 0x3dc3ddbaf446e486176022a33dc3ddbaf446e486176022a31ee1eedd7a2372430bb011519ee1eedd7a2372430bb0115182c6fe8acab9e2c12aece3b682c6fe8acab9e2c12aece3b6808829e76318797a8afce87e108829e76318797a8afce87e11680f4e5783bd9a6a31f8e455680f4e5783bd9a6a31f8e455a49b1de9943abd53b6746d7fa49b1de9943abd53b6746d7eab1d96313485990638926df4ab1d96313485990638926df44d00b8f5a9069fac1f9b5292cd00b8f5a9069fac1f9b5292a19ab846d7c42046522f1ef1619ab846d7c42046522f1ef157264407b31463b7beb89abcd7264407b31463b7beb89abcc773155532fe0412fdb61cfc8773155532fe0412fdb61cfc83118b8d7bb6f15c1861a89b8b118b8d7bb6f15c1861a89b8b7595c2d20dff1c24e82530977595c2d20dff1c24e8253095a8a7ea571f137e47eb2fcf53a8a7ea571f137e47eb2fcf52cdac38d61f8acdb04a4262abcdac38d61f8acdb04a4262ab7e178ff5fe266483aaacb93f7e178ff5fe266483aaacb93f26dfecb06a9bfda535f5b57066dfecb06a9bfda535f5b57044ac117e779192a72cf5dfe424ac117e779192a72cf5dfe42079a04be4b474b8838dd9d9bd00d74d88bd7adfd4e83c61e3b71fb9a211f39c747d2a2233b71fb9a211f39c747d2a2231d7fb8b8f4ba88412804748edd7fb8b8f4ba88412804748ecafbe022352294168dc8120a6afbe022352294168dc8120a68ce5d0a0784d42624ca93c518ce5d0a0784d42624ca93c5136e0ed3cded81ff85a3e4beab6e0ed3cded81ff85a3e4bea9f01a3617b8e7e15ff32f4bc1f01a3617b8e7e15ff32f4bc046df6647ef37acab947d221646df6647ef37acab947d2216ad0606f6fb633382cc8dc395ad0606f6fb633382cc8dc39530faeb4b016b2a5d09cb860e30faeb4b016b2a5d09cb860e0105a8b1d069fea49ed2bd4d4105a8b1d069fea49ed2bd4d5b365166b433f63e2cff596b7b365166b433f63e2cff596b68b6e1698db9de5dcb44af29a8b6e1698db9de5dcb44af29a28c47041f4a3f4bae9f7c59a28c47041f4a3f4bae9f7c59a148085ac6ba6dee3c3ee8ac1148085ac6ba6dee3c3ee8ac10dbd037a1a9219024c4f9b296dbd037a1a9219024c4f9b296779c6d067eb0db54c8a5060efbf5eee3bacab7d09aba2bd77d4ffd0c5afa3321892cebcafd4ffd0c5afa3321892cebcaac7101427d578cab9e923dfe2c7101427d578cab9e923dfe0b5f1c310d1da8a6ff3911646b5f1c310d1da8a6ff39116467270decf7f63d9074edda24a7270decf7f63d9074edda24a
private def w25 : Nat := 0x21015d7b74ed4751aecddb9961015d7b74ed4751aecddb99553d1d3a9818daa62969447e953d1d3a9818daa62969447e8a9588909ade9942d3e9ca00ea9588909ade9942d3e9ca00e0bb1b8cf22a4213ac85d5b6a0bb1b8cf22a4213ac85d5b6a2ce65cc84056da31b21c9ac6ace65cc84056da31b21c9ac69ea030964adcd46dc1e5516adea030964adcd46dc1e5516ac847cf3f6bdbe0df05b54b306847cf3f6bdbe0df05b54b306358b5fca13e91a2b12cda749b58b5fca13e91a2b12cda7499c94545093356b8f980114079c94545093356b8f98011407865606f469878af2ebe92847465606f469878af2ebe92847436a5e6cc4b737d196798d65f36a5e6cc4b737d196798d65f6238d4dc94471199c0b009a3e238d4dc94471199c0b009a38cbf1d480ebef0d9bd0ab1d78cbf1d480ebef0d9bd0ab1d7848686242a1517af262da108848686242a1517af262da108808dc9bc9db04548cb6b9d50308dc9bc9db04548cb6b9d5034056eb3c6732db5e596cecd54056eb3c6732db5e596cecd500c103d769c437c71723717c40c103d769c437c71723717c4c8a5580e3ab86c8b2f3c334ac8a5580e3ab86c8b2f3c334aade2a57eab77615b09f9f51202dea1f2497c7b6e86bd1f036b8c31087c5d5b86fe41040ceb8c31087c5d5b86fe41040c941f0bdc7785479a30590bd6141f0bdc7785479a30590bd609ee7a10b587a67d9d05e6a849ee7a10b587a67d9d05e6a84104ddbafaa70d406c748555b104ddbafaa70d406c748555b642f4bf8d5b934806e83a218642f4bf8d5b934806e83a2182a5b308ecddce4be6a06d4816a5b308ecddce4be6a06d48142e2e975c64d49a75150c5bde2e2e975c64d49a75150c5bde2f672a6a8c66ecf3e9db84552f672a6a8c66ecf3e9db845502ce71b72b4a37f4ecdffc8502ce71b72b4a37f4ecdffc850fa1eed9869cfb320c8d3cb30fa1eed9869cfb320c8d3cb31bc4a28405b64e551c35746fdbc4a28405b64e551c35746fc140eaa6e48cecc5f2ff426e6140eaa6e48cecc5f2ff426e61ec99c11db96dd6d8cbf3be21ec99c11db96dd6d8cbf3be23566aff4623481f2d005a122f566aff4623481f2d005a122da2e5ce2fc3df255924642395a2e5ce2fc3df255924642394b01f9111b70b7145e92c52f10b582f33c806090f87e6f6ac0748c62ed7b7738c552ca2728748c62ed7b7738c552ca272a01c7d3c3af7e68301296296201c7d3c3af7e683012962960bc95b29ec0e936a12a474f36bc95b29ec0e936a12a474f3690857ab06d4524f89b02e06090857ab06d4524f89b02e060
private def w26 : Nat := 0x38578e683fd000ddca7de58338578e683fd000ddca7de58300f1f898e223897115c8b24920f1f898e223897115c8b249276d87c2720e085627a2b66d776d87c2720e085627a2b66d756311112a00d5b33c1feb5aed6311112a00d5b33c1feb5aeaa12d98d61355dbfd84958e6aa12d98d61355dbfd84958e698beb85e9cb6ce1c75c320d3b8beb85e9cb6ce1c75c320d3abd45e7afef241bc96ec0da9fbd45e7afef241bc96ec0da9f0609abc184bc626fb89f5c268609abc184bc626fb89f5c26be4ea3843de6148c1c9834f33e4ea3843de6148c1c9834f304f4cd84d1657bdb7a8f467504f4cd84d1657bdb7a8f467506039fb2ac14e4fd5c37fed456039fb2ac14e4fd5c37fed451bf6df9b4782dc7453b911e29bf6df9b4782dc7453b911e28b88970d35dbdd83978cf8504b88970d35dbdd83978cf850511c3b7d3b79d2257349a760911c3b7d3b79d2257349a7608c8be54188a11190aee5ada2bc8be54188a11190aee5ada2b7b4d71d73d8bd670d23ff8937b4d71d73d8bd670d23ff8933c79bddbf91ceab507788df5bc79bddbf91ceab507788df59f0de18ee77ac5ddcfd752891f0de18ee77ac5ddcfd752890f7d85a4012d9549f9e6f42359cccdc1d3628ba4faea068cd1080fa2053ee7d08f5d0c6a01080fa2053ee7d08f5d0c6a0257772c431ab41208afbbe32657772c431ab41208afbbe325014a5ba0df6bfd28bdd98f67014a5ba0df6bfd28bdd98f66d6d5ce6b7f43deb8ed0886bcd6d5ce6b7f43deb8ed0886bc5261acbdac7b0619f46f3dddd261acbdac7b0619f46f3dddb395d20086e827702523589cb395d20086e827702523589c8ad0c43eebf75d6f7c7321814ad0c43eebf75d6f7c7321814db5585b7a61e141d27336fb9db5585b7a61e141d27336fb93ffe06b2ecf4bbb81e20745abffe06b2ecf4bbb81e20745a98875fa35b64d150485cf2e0d8875fa35b64d150485cf2e0dd897afc1a14f9fd8e4517e3dd897afc1a14f9fd8e4517e3c309b91415f2c1b248fd05764309b91415f2c1b248fd057643ffc968f9053e3ee4fa34eda3ffc968f9053e3ee4fa34eda222f8220d066d388b8def9e3a22f8220d066d388b8def9e384f84458fb65e37c8c33191d24f84458fb65e37c8c33191d23d1b2419282925990b528a5e153f78b76198426d642ecfc161ae995ce570eb62863063e9e1ae995ce570eb62863063e99a4b42417521b69c1bfe9b0c5a4b42417521b69c1bfe9b0c429e3d43be226cf5f0f287efc29e3d43be226cf5f0f287efcd01df406a96e7bd1cb2e93b7d01df406a96e7bd1cb2e93b7
private def w27 : Nat := 0x461e6355069fc63d0ce04a40461e6355069fc63d0ce04a4a224e64816e7263b9e679690a224e64816e7263b9e6796902dc57ecea783cf8dd27c96e62dc57ecea783cf8dd27c96e62dd72042bea129ff53c4a4bc2dd72042bea129ff53c4a4bc2e422fea8ef028955d913aa6ae422fea8ef028955d913aa69cf9af009172cb51689cfa079cf9af009172cb51689cfa0784e2aad3cf2ed737533df2dd04e2aad3cf2ed737533df2dd02fb1b075fa2c0bbadf38859a2fb1b075fa2c0bbadf38859a35385fe4370cd0a4895f82f675385fe4370cd0a4895f82f652c849a42a60b82de6de44f9d2c849a42a60b82de6de44f9c570c8c0547a2558c794c64ed570c8c0547a2558c794c64ed7d735e0a02392bf3d1414fc9fd735e0a02392bf3d1414fc9ba550c9cda904bd5ee6f85603a550c9cda904bd5ee6f85600afa66020ab792095a5447abaafa66020ab792095a5447aba9a3b00d921d8717a09af9fb39a3b00d921d8717a09af9fb34ce977c5a898ea978d9d3814cce977c5a898ea978d9d3814a38781862eafbc2f54b5c36b638781862eafbc2f54b5c36b4e686d358aa15803d5d67cc48e686d358aa15803d5d67cc481aa1617325d8103c660502904fd303229d8736dcfafda43e02fde122804de9c79b69dd8982fde122804de9c79b69dd89bfb186e7bfe3418ba8dc4d39bfb186e7bfe3418ba8dc4d399c20de9edd7b7c082f7e64287c20de9edd7b7c082f7e642866efb175f2bee4eba37168b3a6efb175f2bee4eba37168b3a0640670182b943e11a5d2f8f8640670182b943e11a5d2f8fbb71df6f3b47a9e980616e7f3b71df6f3b47a9e980616e7f0281d7919d0e219660254dc94281d7919d0e219660254dc948295683b7fe674a7a4d5889b8295683b7fe674a7a4d5889b5a3537931aacd8962d590f395a3537931aacd8962d590f391e059ed2b375cd196d82bcfb5e059ed2b375cd196d82bcfb415c74463927c53e597037f5c15c74463927c53e597037f5c89e1b003b04fe4af6718313089e1b003b04fe4af67183130371895186dd117f864752c08371895186dd117f864752c0834ebf540936177c99fc9a59a74ebf540936177c99fc9a59a4c112d8e32c7176274ef79528c112d8e32c7176274ef795281b31e3b85a281a93eff3dced3f0374d7ad41601ee5b7ec1c7379946d7a1a22e9d9b5dc1af379946d7a1a22e9d9b5dc1a917af935a57f79585875955f517af935a57f79585875955f4de3b7a7f97503f8e09bcca70de3b7a7f97503f8e09bcca70bb5f8600b47ab263ce8031d1bb5f8600b47ab263ce8031d1
private def w28 : Nat := 0x1ec58902a124f23c1bbd07281ec58902a124f23c1bbd072813b396be094691f3514c768c13b396be094691f3514c768ccc0b4231d12d5fc447f6529fcc0b4231d12d5fc447f6529f594055456b2633b3be9ebc87d94055456b2633b3be9ebc87b17f694b7bb7be0b08c7fef9717f694b7bb7be0b08c7fef95ab274a67801994287f693999ab274a67801994287f6939986b3aa9337e5572f2e814d0716b3aa9337e5572f2e814d0715fe06280767ec2ff30f3295f5fe06280767ec2ff30f3295f16497946422620d2a9d1b4a896497946422620d2a9d1b4a887e79a33e764b65f179b5998a7e79a33e764b65f179b5998abd34ce8c4b560c601fa21d58bd34ce8c4b560c601fa21d58276d9a18d12f37ca37cb165aa76d9a18d12f37ca37cb165a93dc9faa8e6ff02b5219ebd513dc9faa8e6ff02b5219ebd502328cdebe06da1fbc5408c762328cdebe06da1fbc5408c7613e7980cdea798053f33760613e7980cdea798053f33760624e253c7df9813b1fa41bd9924e253c7df9813b1fa41bd991c64ad4c2e9957ae288875b0dc64ad4c2e9957ae288875b0d8e16ce8f90084b4f631289838e16ce8f90084b4f63128982c4421bbd31bdbb07f058710805d01d3d154961a465192ae762bb43fba51e93918c2fb1a262bb43fba51e93918c2fb1a22cc537c78c3ba1ebf9a5c2da6cc537c78c3ba1ebf9a5c2da40a52718f4c0f958337fdb39c0a52718f4c0f958337fdb39cb4181b981bc02add37a8df14b4181b981bc02add37a8df1448f88e85f0f357adff485a80c8f88e85f0f357adff485a80b95b1b25632c5c4e54e90d40395b1b25632c5c4e54e90d4013fed3e4bf14a58b8740777b93fed3e4bf14a58b8740777b8fa11684e37caa8b7b76f8641fa11684e37caa8b7b76f864146ec4b0d978723f8c2a565b8c6ec4b0d978723f8c2a565b8bd263c197a2f7f4f97937f503d263c197a2f7f4f97937f500a2399179fc697a1345379d4ea2399179fc697a1345379d4eda893dad06a123ca0cec4b73da893dad06a123ca0cec4b730f7f077355187f109ce359538f7f077355187f109ce35953bd3ac78cda9efadbb2c837b0fd3ac78cda9efadbb2c837b0d410e724d8d9ee3ebb346888b410e724d8d9ee3ebb346888a54dd13adcc263dac5073b6b01b7885e665e7f4700b90d23070cd1f3936235f2f6b795e0570cd1f3936235f2f6b795e053ec51a302108e265dea882f1fec51a302108e265dea882f1d76228ed987445b07eaf7ccf976228ed987445b07eaf7ccf8bd222a85a09ba1116a5617ecbd222a85a09ba1116a5617ec
private def w29 : Nat := 0x10408d69394af7a1f93deb4290408d69394af7a1f93deb42927cac8b23e5da74572f5327527cac8b23e5da74572f53274fc23479cd50044071dd5cbf8fc23479cd50044071dd5cbf85243e91f5ceba029cd8f473bd243e91f5ceba029cd8f473b81dee1800900a25dd9f62cec81dee1800900a25dd9f62cec852a1e3eb295c889ef0c497e852a1e3eb295c889ef0c497e8e8424d307022b9ceadd56a3de8424d307022b9ceadd56a3d3345ad0ded28db3d3efdab73b345ad0ded28db3d3efdab7394abb859821571d54c567b95d4abb859821571d54c567b95cd6209f1460dc0dd9662403b6d6209f1460dc0dd9662403b68408b721652fae97dfd3d96f8408b721652fae97dfd3d96f5968cc8ccc50a21f43036bc45968cc8ccc50a21f43036bc4174151e2ebf8a0cd1205bddc174151e2ebf8a0cd1205bddc1087b1f36a17e36aafd36fdd5087b1f36a17e36aafd36fdd4af6eaa4e47f85813348aaeecaf6eaa4e47f85813348aaeec53e6bc78d54b8c9687d0efac53e6bc78d54b8c9687d0efac2266ecf942be03804f33b5d1e266ecf942be03804f33b5d1d305214f3d1336e59c6e8a92d305214f3d1336e59c6e8a92ce753399c2bfff9e4f7868b23c80e6b72bc7ae7cc3e380fed03bf330a6444590a49de8da703bf330a6444590a49de8da7144caae2d858700e278e22a5544caae2d858700e278e22a548cdfd526f82ef284ba99c2828cdfd526f82ef284ba99c2829cd9961ddf341431a41d9f709cd9961ddf341431a41d9f7025f1478e94d9d4a7fc4abaa725f1478e94d9d4a7fc4abaa71f7df5723da2dc681b033d7c9f7df5723da2dc681b033d7c9ace06be340b96094f6502d11ace06be340b96094f6502d104dc7bc4222f47c1ce371d2aa4dc7bc4222f47c1ce371d2aa733b548e0f653182a838bb54733b548e0f653182a838bb54131f81a3964289f7c3cd2286531f81a3964289f7c3cd228649d318216ea965410c630ba589d318216ea965410c630ba58ac1252fc04476f78cb720793ac1252fc04476f78cb72079376ca16567085a3ac8f94b94876ca16567085a3ac8f94b9482725bb486938eec202b14eeda725bb486938eec202b14eed924951a25b6f2e0dc2bb44db324951a25b6f2e0dc2bb44db2fea26bffb6df7fba529cdb34f061705c7922c34a591fe86e07a08190982a20c00f1cd8f807a08190982a20c00f1cd8f83c95700156ac5873859671d03c95700156ac5873859671d00182b859d9089bcd0e346a812182b859d9089bcd0e346a812d65ce180b636ec0e42f09823d65ce180b636ec0e42f09823
private def w30 : Nat := 0x308c0d836b6ed9de7d387524f08c0d836b6ed9de7d387524d174b37e5bb617c83e2d22ba7174b37e5bb617c83e2d22ba62a285e1197824272b37d05ae2a285e1197824272b37d05ae235c056c7b527f15e58866c2235c056c7b527f15e58866c22ec04d013ab3e79d3e034fef2ec04d013ab3e79d3e034fef16c1753c49ba87025d7763ee16c1753c49ba87025d7763ee0c639b66bba8090630404a9abc639b66bba8090630404a9ab02798930a8cfeb2dcdeb72b882798930a8cfeb2dcdeb72b882c47a29293a3c4de8f9fa3702c47a29293a3c4de8f9fa370e0746e8985ec989dd0e35550e0746e8985ec989dd0e35550c62608f28c78cd2929cf7a84c62608f28c78cd2929cf7a8461b060a2fe8a7ca06e6b913a61b060a2fe8a7ca06e6b913a28092a1e3552dcc12620159468092a1e3552dcc1262015944477795019448d6755bba1fbe477795019448d6755bba1fbe72a26b7ccf84af0fb6cfe3e672a26b7ccf84af0fb6cfe3e6038cdbdd1fcbb69c69ed7062838cdbdd1fcbb69c69ed7062bb9fe829c2e90047370280befb9fe829c2e90047370280bed13176e411243c82a36a3d2f913176e411243c82a36a3d2f8930873f2636d15479c33dde7c62e4acb5978c4da800694c01a53a70e5f98a026cc692e711a53a70e5f98a026cc692e71102fb22dadd2d57be6428ace902fb22dadd2d57be6428ace8c5e83539b9c3b2627ac278c8c5e83539b9c3b2627ac278c840ded85190782e3a2e00bc8540ded85190782e3a2e00bc85395429f215a6ace2351ec99f395429f215a6ace2351ec99f2510497cd74659e02b61b08e6510497cd74659e02b61b08e51183750e688dd1382e1b0d111183750e688dd1382e1b0d10536ebc015829d852b5cd7863536ebc015829d852b5cd7863400ddcdf56a52f8ddb15b7bfc00ddcdf56a52f8ddb15b7bf8be91769102310273528bc4a8be91769102310273528bc4a9abdcf4fd6e4c44ea8a19c0c5abdcf4fd6e4c44ea8a19c0c4c0793c2a5f04c3d3c3353016c0793c2a5f04c3d3c33530164d7c10cbf190c509634a72df4d7c10cbf190c509634a72df1bc71ef5cc920b5559e025a45bc71ef5cc920b5559e025a44824132d6d42d214fbe975b22824132d6d42d214fbe975b22b8072cb65e252c8166bcf0748b8f84b6728253e22bd2ccd65936748613e1bb5a199f28fc5936748613e1bb5a199f28fc02a035683ce0a2a3ef257dca82a035683ce0a2a3ef257dca841138712e1b1f98b869bb4ae41138712e1b1f98b869bb4ae61accf1937f390fe9fd70c2061accf1937f390fe9fd70c20
private def w31 : Nat := 0x1669b4152f2e4626ce7eadc41669b4152f2e4626ce7eadc41ddaa4071cdfbf1303d9d3bc3ddaa4071cdfbf1303d9d3bc28c2129f0184378af33391a108c2129f0184378af33391a101c08b1fcb52282c1e88abb4f1c08b1fcb52282c1e88abb4f3575990bb094e65c34c699957575990bb094e65c34c699954713314f66600e7b6664df800713314f66600e7b6664df800084ee844fac8e5a9606c9154084ee844fac8e5a9606c91543a080441b277a1a2cb2917dbba080441b277a1a2cb2917db897e07243125ac2816922b15897e07243125ac2816922b159cca3fe2c0f6b0813520fea53cca3fe2c0f6b0813520fea52b7fd0481feacb11621ef6777b7fd0481feacb11621ef67771f7e2ffb8d76bbd632ed1de99f7e2ffb8d76bbd632ed1de98df4bddee36268e5a124997b4df4bddee36268e5a124997b4bf10be06df47d7c908022d74bf10be06df47d7c908022d74376c85033f2fec2af1eb2e1e376c85033f2fec2af1eb2e1e062087ded692f102b7a92da6062087ded692f102b7a92da61821c22a4610bb2ac5e58fea5821c22a4610bb2ac5e58fea4410a3b3a3df1bbe2c96afefc410a3b3a3df1bbe2c96afefcd052c6c3a2bff6dc592db19191ec42efba10843ea8870e1b4a5bc57a5d94131cc945c2294a5bc57a5d94131cc945c22929aab2f5f03ec5e506837a45e9aab2f5f03ec5e506837a45dcac96221ce41ddfdf907e56dcac96221ce41ddfdf907e56c8b4c92db4ebb3269229f67828b4c92db4ebb3269229f67826752240610eb92466a66bcf66752240610eb92466a66bcf615b9aafed4b83b47564b413915b9aafed4b83b47564b41391d91e07fb97eb291f72cbfa9fd91e07fb97eb291f72cbfa9ee4e960692d821d432ebbde9ce4e960692d821d432ebbde9c774d870dfba5c134f7c956e6f74d870dfba5c134f7c956e687236e4fa137d3072ee9e188c7236e4fa137d3072ee9e188d4419ed743ddc245433ebdb754419ed743ddc245433ebdb744ecd983ec106ff9630712afd4ecd983ec106ff9630712afd4ab2d7fc26508b7fb7092416cab2d7fc26508b7fb70924168a9f9d1bd05ff6f64a2c65d94a9f9d1bd05ff6f64a2c65d94579b16de4eedb0647095fc42579b16de4eedb0647095fc42663ecd892f359ffcc6a58759378fa82cdf0ba5b48cad446e7e03b25e3b012827dd8968cbfe03b25e3b012827dd8968cbbf5c3f17341d46c5c3df23daff5c3f17341d46c5c3df23dade222b6c869d7b2c303ff3807e222b6c869d7b2c303ff380604e7d117a7ae3e69c0ca8ada04e7d117a7ae3e69c0ca8ada

private theorem c0 : Nat.beq (run 15 w1) w0=true := by decide +kernel
private theorem c1 : Nat.beq (run 15 w2) w1=true := by decide +kernel
private theorem c2 : Nat.beq (run 15 w3) w2=true := by decide +kernel
private theorem c3 : Nat.beq (run 15 w4) w3=true := by decide +kernel
private theorem c4 : Nat.beq (run 15 w5) w4=true := by decide +kernel
private theorem c5 : Nat.beq (run 15 w6) w5=true := by decide +kernel
private theorem c6 : Nat.beq (run 15 w7) w6=true := by decide +kernel
private theorem c7 : Nat.beq (run 15 w8) w7=true := by decide +kernel
private theorem c8 : Nat.beq (run 15 w9) w8=true := by decide +kernel
private theorem c9 : Nat.beq (run 15 w10) w9=true := by decide +kernel
private theorem c10 : Nat.beq (run 15 w11) w10=true := by decide +kernel
private theorem c11 : Nat.beq (run 15 w12) w11=true := by decide +kernel
private theorem c12 : Nat.beq (run 15 w13) w12=true := by decide +kernel
private theorem c13 : Nat.beq (run 15 w14) w13=true := by decide +kernel
private theorem c14 : Nat.beq (run 15 w15) w14=true := by decide +kernel
private theorem c15 : Nat.beq (run 15 w16) w15=true := by decide +kernel
private theorem c16 : Nat.beq (run 15 w17) w16=true := by decide +kernel
private theorem c17 : Nat.beq (run 15 w18) w17=true := by decide +kernel
private theorem c18 : Nat.beq (run 15 w19) w18=true := by decide +kernel
private theorem c19 : Nat.beq (run 15 w20) w19=true := by decide +kernel
private theorem c20 : Nat.beq (run 15 w21) w20=true := by decide +kernel
private theorem c21 : Nat.beq (run 15 w22) w21=true := by decide +kernel
private theorem c22 : Nat.beq (run 15 w23) w22=true := by decide +kernel
private theorem c23 : Nat.beq (run 15 w24) w23=true := by decide +kernel
private theorem c24 : Nat.beq (run 15 w25) w24=true := by decide +kernel
private theorem c25 : Nat.beq (run 15 w26) w25=true := by decide +kernel
private theorem c26 : Nat.beq (run 15 w27) w26=true := by decide +kernel
private theorem c27 : Nat.beq (run 15 w28) w27=true := by decide +kernel
private theorem c28 : Nat.beq (run 15 w29) w28=true := by decide +kernel
private theorem c29 : Nat.beq (run 15 w30) w29=true := by decide +kernel
private theorem c30 : Nat.beq (run 15 w31) w30=true := by decide +kernel

private theorem u0 : Upto 0 w0 := first (by decide +kernel)
private theorem u1 : Upto 1 w1 := extend u0 (by decide +kernel) c0
private theorem u2 : Upto 2 w2 := extend u1 (by decide +kernel) c1
private theorem u3 : Upto 3 w3 := extend u2 (by decide +kernel) c2
private theorem u4 : Upto 4 w4 := extend u3 (by decide +kernel) c3
private theorem u5 : Upto 5 w5 := extend u4 (by decide +kernel) c4
private theorem u6 : Upto 6 w6 := extend u5 (by decide +kernel) c5
private theorem u7 : Upto 7 w7 := extend u6 (by decide +kernel) c6
private theorem u8 : Upto 8 w8 := extend u7 (by decide +kernel) c7
private theorem u9 : Upto 9 w9 := extend u8 (by decide +kernel) c8
private theorem u10 : Upto 10 w10 := extend u9 (by decide +kernel) c9
private theorem u11 : Upto 11 w11 := extend u10 (by decide +kernel) c10
private theorem u12 : Upto 12 w12 := extend u11 (by decide +kernel) c11
private theorem u13 : Upto 13 w13 := extend u12 (by decide +kernel) c12
private theorem u14 : Upto 14 w14 := extend u13 (by decide +kernel) c13
private theorem u15 : Upto 15 w15 := extend u14 (by decide +kernel) c14
private theorem u16 : Upto 16 w16 := extend u15 (by decide +kernel) c15
private theorem u17 : Upto 17 w17 := extend u16 (by decide +kernel) c16
private theorem u18 : Upto 18 w18 := extend u17 (by decide +kernel) c17
private theorem u19 : Upto 19 w19 := extend u18 (by decide +kernel) c18
private theorem u20 : Upto 20 w20 := extend u19 (by decide +kernel) c19
private theorem u21 : Upto 21 w21 := extend u20 (by decide +kernel) c20
private theorem u22 : Upto 22 w22 := extend u21 (by decide +kernel) c21
private theorem u23 : Upto 23 w23 := extend u22 (by decide +kernel) c22
private theorem u24 : Upto 24 w24 := extend u23 (by decide +kernel) c23
private theorem u25 : Upto 25 w25 := extend u24 (by decide +kernel) c24
private theorem u26 : Upto 26 w26 := extend u25 (by decide +kernel) c25
private theorem u27 : Upto 27 w27 := extend u26 (by decide +kernel) c26
private theorem u28 : Upto 28 w28 := extend u27 (by decide +kernel) c27
private theorem u29 : Upto 29 w29 := extend u28 (by decide +kernel) c28
private theorem u30 : Upto 30 w30 := extend u29 (by decide +kernel) c29
private theorem u31 : Upto 31 w31 := extend u30 (by decide +kernel) c30

/-- **Every ancestor of the all-black row at depths 1 to 1,015,809 repeats every 192 cells.** -/
theorem black_ancestor_period {z : Int → Bool} {h : Nat} (pos : 1 ≤ h) (deep : h ≤ 1015809)
    (black : evol z h=(fun _ => true)) : Period z 192 := by
  obtain ⟨W,H⟩ := u31.1 h pos deep
  obtain ⟨i,_,s,e⟩ := H z black
  intro q
  rw [e,e,show q+((192:Nat):Int)+s=q+s+((192:Nat):Int) by omega]
  exact cell_period W i _

end Ruliology.CellularAutomata.Rule30BlackAncestorCensus
end

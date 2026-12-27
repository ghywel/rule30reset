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
  Rule30JenRL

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

MASKS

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

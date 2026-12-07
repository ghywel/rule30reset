import Ruliology.CellularAutomata.Rule30LeftReset

/-! Fixed observers in each finite window, with arbitrarily large separation
between the observers as the launch age increases. The left and right edges
preserve the two traces independently. -/
namespace EdgePairs
open Ruliology.CellularAutomata
open Rule30Jen (cell)
open Rule30Diagonals

private def step (east : Bool) (v : Nat) : Nat :=
  (if east then v ^^^ ((v <<< 1) ||| (v <<< 2)) else
    (v <<< 2) ^^^ ((v <<< 1) ||| v)) % 2^75

private def run (east : Bool) (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => step east (run east v t)

private theorem run_add (e : Bool) (v a : Nat) : ∀ b,
    run e v (a+b) = run e (run e v a) b
  | 0 => rfl
  | b+1 => by rw [← Nat.add_assoc, run, run, run_add e v a b]

private def diag (e : Bool) := if e then R else D

private theorem semantics (e : Bool) (t : Nat) : ∀ j < 75,
    (run e 1 t).testBit j = diag e j t := by
  induction t with
  | zero =>
    intro j hj
    cases j with
    | zero => cases e <;> decide
    | succ j =>
      have hb : (1 : Nat).testBit (j+1) = false := by
        cases eq : (1 : Nat).testBit (j+1) with
        | false => rfl
        | true => have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp eq; omega
      cases e <;> simp [run,diag,D,R,Rule30Jen.cell,hb] <;> omega
  | succ t ih =>
    intro j hj
    simp only [run,step,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    cases e <;> dsimp [diag] at ih ⊢
    · rcases j with _ | j
      · simpa [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,D_zero] using ih 0 (by decide)
      rcases j with _ | j
      · simp [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,ih 0 (by decide),D_zero,D_one]
      · rw [D_step]
        simp [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,ih j (by omega),ih (j+1) (by omega),ih (j+2) hj]
    · rcases j with _ | j
      · simpa [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,R_zero] using ih 0 (by decide)
      rcases j with _ | j
      · rw [R_one_succ]
        simp [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,ih 0 (by decide),ih 1 (by decide),R_zero]
      · rw [R_step]
        simp [Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,ih j (by omega),ih (j+1) (by omega),ih (j+2) hj]

private def jump (e : Bool) : Nat → Nat → Nat
  | 0, v => step e v
  | k+1, v => jump e k (jump e k v)

private theorem jump_spec (e : Bool) : ∀ k v, jump e k v = run e v (2^k)
  | 0, _ => rfl
  | k+1, v => by
    rw [jump,jump_spec e k v,jump_spec,Nat.pow_succ,Nat.mul_two,run_add]

set_option maxRecDepth 12000 in
private theorem left_repeat (t k : Nat) (h : 128 ≤ t) :
    run false 1 (t+k*8) = run false 1 t := by
  have cycle : run false 1 (128+8) = run false 1 128 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : t+(k+1)*8 = (128+8)+(t+k*8-128) := by omega
    rw [eq,run_add,cycle,←run_add,show 128+(t+k*8-128) = t+k*8 by omega,ih]

private theorem right_repeat (t d m k : Nat) (hd : d ≤ m) :
    R d (t+k*2^m) = R d t := by
  have per := Rule30LeftReset.periodic_iter (s:=0) (fun u (_ : 0 ≤ u) => R_periodic d u)
    (k*2^(m-d)) t (Nat.zero_le _)
  rw [Nat.mul_assoc,←Nat.pow_add,show m-d+d=m by omega] at per
  exact per

/-- Any finite vertical word observed on or west of the right edge reappears
arbitrarily far east with lag equal to the spatial separation. This includes
every finite word observed in the centre. -/
theorem finite_word_east (a d length k : Nat) (u : Fin length) :
    let s := k * 2^(d+length)
    cell (a+s+u.val) ((a:Int)-d+s) = cell (a+u.val) ((a:Int)-d) := by
  let s := k * 2^(d+length)
  have h := right_repeat (a+u.val) (d+u.val) (d+length) k (by omega)
  change R (d+u.val) (a+u.val+s) = R (d+u.val) (a+u.val) at h
  dsimp [R] at h
  rw [show a+u.val+s=a+s+u.val by omega,
      show (a:Int)+u.val+s-((d:Int)+u.val)=a-d+s by omega,
      show (a:Int)+u.val-((d:Int)+u.val)=a-d by omega] at h
  exact h

/-- Transfer a finite pair of windows outwards by s=k·2^m. The signed shift
is opposite on the two physical sites, and adds s to both ages. -/
theorem opposite_edge_lift (a lag s d f m k : Nat) (hs : s=k*2^m)
    (hm : 3 ≤ m) (ha : 128 ≤ a) (u : Nat) (hd : d+u < 75) (hf : f+u ≤ m) :
    cell (a+s+u) ((d:Int)-a-s) = cell (a+u) ((d:Int)-a) ∧
    cell (a+lag+s+u) ((a:Int)+lag-f+s) = cell (a+lag+u) ((a:Int)+lag-f) := by
  have sl : ∃ z, s=z*8 := by
    refine ⟨k*2^(m-3),?_⟩
    rw [hs,Nat.mul_assoc,show (8:Nat)=2^3 by decide,←Nat.pow_add,show m-3+3=m by omega]
  obtain ⟨z,hz⟩ := sl
  have wl : D (d+u) (a+u+s) = D (d+u) (a+u) := by
    change diag false (d+u) _ = diag false (d+u) _
    rw [←semantics _ _ _ hd,←semantics _ _ _ hd,hz,left_repeat _ _ (by omega)]
  have er := right_repeat (a+lag+u) (f+u) m k hf
  rw [←hs] at er
  dsimp [D] at wl
  dsimp [R] at er
  constructor
  · rw [show a+u+s=a+s+u by omega, show (d:Int)+u-(a+u+s)=d-a-s by omega,
      show (d:Int)+u-(a+u)=d-a by omega] at wl
    exact wl
  · rw [show a+lag+u+s=a+lag+s+u by omega,
      show (a:Int)+lag+u+s-(f+u)=a+lag-f+s by omega,
      show (a:Int)+lag+u-(f+u)=a+lag-f by omega] at er
    exact er

private abbrev leftBase := 0x2bd062e7e17e2f1e713
private abbrev rightBase13 := 0x267883a581000000001
private abbrev rightBase17 := 0xf917cf780000000001

private theorem left13 : run false 1 8192 = leftBase := by
  rw [show 8192=128+1008*8 by decide,left_repeat 128 1008 (by decide)]
  exact (by decide +kernel : jump false 7 1 = leftBase) ▸ (jump_spec false 7 1).symm

private theorem left17 : run false 1 131072 = leftBase := by
  rw [show 131072=8192+15360*8 by decide,left_repeat 8192 15360 (by decide),left13]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem right13 : run true 1 8192 = rightBase13 := by
  rw [show (8192:Nat)=2^13 by decide,←jump_spec]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem right17 : run true 1 131072 = rightBase17 := by
  rw [show (131072:Nat)=2^17 by decide,←jump_spec]
  decide +kernel

private theorem base_word (e : Bool) (a v pre d n word : Nat)
    (base : run e 1 a = v)
    (check : ∀ i : Fin n, (run e v (pre+i.val)).testBit (d+i.val) = word.testBit i.val)
    (i : Fin n) (bound : d+i.val < 75) :
    diag e (d+i.val) (a+pre+i.val) = word.testBit i.val := by
  rw [←semantics e _ _ bound,Nat.add_assoc,run_add,base,check]

/-- For every k there are two fixed columns, separation 16380+2s,
which read the same 28-bit word with lag +4. Bits are read low end first. -/
theorem lagged_copy (k : Nat) (i : Fin 28) :
    let s := k*2^35
    cell (8192+s+i.val) (-8192-(s:Int)) = (0xc3da33b:Nat).testBit i.val ∧
    cell (8196+s+i.val) (8188+(s:Int)) = (0xc3da33b:Nat).testBit i.val := by
  dsimp only
  have L := base_word false 8192 leftBase 0 0 28 0xc3da33b left13 (by decide) i (by omega)
  have Rw := base_word true 8192 rightBase13 4 8 28 0xc3da33b right13 (by decide) i (by omega)
  have lift := opposite_edge_lift 8192 4 (k*2^35) 0 8 35 k rfl (by decide) (by decide)
    i.val (by omega) (by omega)
  refine ⟨lift.1.trans ?_, lift.2.trans ?_⟩
  · dsimp [diag,D] at L
    rw [show (0:Int)+i.val-((8192:Int)+i.val) = -8192 by omega] at L
    exact L
  · dsimp [diag,Rule30Diagonals.R] at Rw
    rw [show (8196:Int)+i.val-((8:Int)+i.val) = 8188 by omega] at Rw
    exact Rw

/-- At arbitrarily large separation, two simultaneously observed columns read
these busy 32-bit words. They disagree exactly once per seven ticks. -/
theorem seven_phase (k : Nat) (i : Fin 32) :
    let s := k*2^54
    cell (131087+s+i.val) (-131044-(s:Int)) = (0x72697942:Nat).testBit i.val ∧
    cell (131087+s+i.val) (131064+(s:Int)) = (0x32e87b46:Nat).testBit i.val ∧
    xor (cell (131087+s+i.val) (-131044-(s:Int)))
        (cell (131087+s+i.val) (131064+(s:Int))) = decide (i.val%7=2) := by
  dsimp only
  have L := base_word false 131072 leftBase 15 43 32 0x72697942 left17 (by decide) i (by omega)
  have Rw := base_word true 131072 rightBase17 15 23 32 0x32e87b46 right17 (by decide) i (by omega)
  have lift := opposite_edge_lift 131087 0 (k*2^54) 43 23 54 k rfl (by decide) (by decide)
    i.val (by omega) (by omega)
  dsimp [diag,D] at L
  dsimp [diag,Rule30Diagonals.R] at Rw
  rw [show (43:Int)+i.val-((131087:Int)+i.val) = -131044 by omega] at L
  rw [show (131087:Int)+i.val-((23:Int)+i.val) = 131064 by omega] at Rw
  have l : cell (131087+k*2^54+i.val) (-131044-((k*2^54:Nat):Int)) =
      (0x72697942:Nat).testBit i.val := lift.1.trans L
  have r : cell (131087+k*2^54+i.val) (131064+((k*2^54:Nat):Int)) =
      (0x32e87b46:Nat).testBit i.val := lift.2.trans Rw
  refine ⟨l,r,?_⟩
  rw [l,r]
  exact (by decide : ∀ j : Fin 32, xor ((0x72697942:Nat).testBit j.val)
    ((0x32e87b46:Nat).testBit j.val) = decide (j.val%7=2)) i

end EdgePairs

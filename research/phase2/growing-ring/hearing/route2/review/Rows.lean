module

public import Fronts
public import Ruliology.CellularAutomata.Rule30EtherExpansion

/-! Two repeating columns beside rows of small spatial period. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Fronts
open Rule30Jen Rule30Realization Rule30SuperluminalWaves Rule30TwoColumns

/-! ### Nine backgrounds

In a table `5` is an eastward leaf and `-5` a westward one. -/

local instance (n : Nat) : OfNat Tree n := ⟨.east n⟩
local instance : Neg Tree := ⟨fun t => match t with | .east n => .west n | t => t⟩

/-- White. -/
def white : Wheel where
  size := 1
  word := 0
  west := 1
  tick := 0
  unit := 1
  lead := 2
  table := [
    -0]

/-- The checkerboard. -/
def checker : Wheel where
  size := 2
  word := 1
  west := 1
  tick := 0
  unit := 5
  lead := 1
  table := [
    .node (.node 6 10) (.node 8 12),.node (.node 0 (.node 8 4)) (.node 8 (.node (.node 6 2) 2))]

/-- The row 1000, which repeats after 8 ticks. -/
def four : Wheel where
  size := 8
  word := 43
  west := 2
  tick := 3
  unit := 2
  lead := 3
  table := [
    -0,-5,-2,-7,-4,-1,-6,.node (-19) (-3)]

/-- The row 11100, which repeats after 5 ticks. -/
def five : Wheel where
  size := 5
  word := 25
  west := 1
  tick := 3
  unit := 3
  lead := 4
  table := [
    -2,-0,-3,0,-4]

/-- The row 11100000, which repeats after 40 ticks. -/
def eight : Wheel where
  size := 40
  word := 106775124383
  west := 5
  tick := 3
  unit := 3
  lead := 4
  table := [
    -0,-3,.node (-2) (.node (.node (.node 0 (.node 11 (-26))) (-12)) (-12)),17,-2,-1,13,-5,-0,-5,-0,-13,-4,-3,
    -12,-3,-0,.node (-11) (-7),-2,-1,-10,.node 0 (-5),23,-5,-0,.node (-13) 19,-4,-3,.node (.node 15 (-2)) (-12),
    -0,3,22,-0,-1,.node (-10) 18,-5,.node (.node 8 (-4)) (.node 19 (-14)),-1,-4,.node 4 (-3)]

/-- The row 111000000, which repeats after 72 ticks. -/
def nine : Wheel where
  size := 72
  word := 2613803756620194135631
  west := 8
  tick := 13
  unit := 16
  lead := 17
  table := [
    -93,0,-43,-17,-137,-4,-15,-2,-0,-48,-59,-70,0,17,-31,-42,-0,.node (-136) (-4),-3,-86,-25,-108,-47,-58,-69,
    -152,0,-30,.node 0 (-17),-0,-63,-2,-0,-0,-35,-46,-57,-0,
    .node (.node (.node (-79) (.node 0 (-151))) (-19)) (-19),-18,-29,-40,-123,-2,-73,.node (-156) (-84),-95,-34,
    -45,-56,-0,-78,-17,.node (-172) (-4),-2,.node (-1) (.node 0 (-50)),0,-0,-11,-94,-33,-44,-55,
    .node (-138) (-17),-17,-16,.node (-3) (.node (-99) (-171)),0,-0,-0,-71,-10]

/-- The row 1011100000, which repeats after 15 ticks. -/
def ten : Wheel where
  size := 30
  word := 300682647
  west := 3
  tick := 8
  unit := 2
  lead := 3
  table := [
    -0,-5,-9,-1,-7,.node 0 (-12),-2,-8,11,-4,-9,-0,-5,-10,-2,-7,8,-3,2,0,-5,-10,-0,-6,.node 5 (-11),
    .node 2 (-3),-7,-16,-4,-9]

/-- The row 100111110000, which repeats after 3 ticks. -/
def twelve : Wheel where
  size := 12
  word := 993
  west := 1
  tick := 8
  unit := 3
  lead := 4
  table := [
    -0,-0,-0,-0,-1,0,-4,.node (-1) (-4),-4,-2,-2,.node (-5) (-2)]

/-- The pattern of 28 cells that repeats after 14 ticks. -/
def fourteen : Wheel where
  size := 28
  word := 57197049
  west := 1
  tick := 6
  unit := 1
  lead := 6
  table := [
    -6,-0,-1,0,-10,-4,-5,-6,-0,-8,-2,-3,-4,-5,9,-0,-8,-2,-3,-4,3,-6,-0,.node 0 (-8),-2,-10,-4,-5]

/-- The nine backgrounds. -/
def settled : List Wheel := [white,checker,four,five,eight,nine,ten,twelve,fourteen]

theorem settled_sound : ∀ w ∈ settled, w.sound = true := by decide +kernel
theorem fourteen_sound : fourteen.sound = true := settled_sound _ (by simp [settled])

theorem settled_lead : ∀ w ∈ settled, 0 < w.lead := by decide +kernel

/-- Each of them drives a finite change west, or is the checkerboard. -/
theorem settled_ends : ∀ w ∈ settled, w.unit < w.lead ∨ w = checker := by
  intro w mem
  simp only [settled,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr rfl
  all_goals exact Or.inl (by decide)

/-- **Nine backgrounds, any row.** A row is one of the nine backgrounds far to the west, and nothing is assumed about
the rest. If two columns of its history repeat, then every column repeats. -/
theorem nine_two {w : Wheel} (mem : w ∈ settled) {o b : Int} {y : Int → Bool} (west : ∀ i, i < b → y i = w.cell o 0 i)
    (two : TwoRepeat y) : ∀ i, Repeats y i :=
  two_force_all (settled_sound w mem) (settled_lead w mem) west two

/-- **Nine backgrounds, finite changes.** After a finite change, of at least one cell, on one of the nine backgrounds
other than the checkerboard, at most one column repeats. -/
theorem nine_finite {w : Wheel} (mem : w ∈ settled) (ne : w ≠ checker) {o l r : Int} {y : Int → Bool}
    (west : ∀ i, i < l → y i = w.cell o 0 i) (east : ∀ i, r < i → y i = w.cell o 0 i)
    (change : ∃ i, y i ≠ w.cell o 0 i) : ¬ TwoRepeat y :=
  finite_change (settled_sound w mem) ((settled_ends w mem).resolve_right ne) west east change

/-! ### Rows on a ring -/

/-- The row that repeats the lowest `n` bits of `m`. -/
def ring (n m : Nat) (i : Int) : Bool := m.testBit (i%n).toNat

/-- One tick on a ring of `n` cells. -/
def turn (n m : Nat) : Nat := ((m<<<1)%2^n ||| m>>>(n-1)) ^^^ (m ||| (m>>>1 ||| (m%2)<<<(n-1)))

def turns (n : Nat) : Nat → Nat → Nat
  | 0, m => m
  | t+1, m => turns n t (turn n m)

private theorem turn_bit {n m i : Nat} (hm : m < 2^n) (hi : i < n) : (turn n m).testBit i =
    rule (m.testBit ((i+(n-1))%n)) (m.testBit i) (m.testBit ((i+1)%n)) := by
  have out (j : Nat) (h : n ≤ j) : m.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) h))
  have l : ((m<<<1)%2^n ||| m>>>(n-1)).testBit i = m.testBit ((i+(n-1))%n) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,decide_eq_true hi,
      Bool.true_and]
    by_cases z : i = 0
    · subst i
      rw [Nat.zero_add,Nat.mod_eq_of_lt (show n-1 < n by omega)]; simp
    · rw [out (n-1+i) (by omega),show i+(n-1) = i-1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),
        decide_eq_true (show i ≥ 1 by omega)]; simp
  have r : (m>>>1 ||| (m%2)<<<(n-1)).testBit i = m.testBit ((i+1)%n) := by
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    by_cases z : i = n-1
    · rw [show i+1 = n by omega,Nat.mod_self,out (1+i) (by omega),z,decide_eq_true (Nat.le_refl _),Nat.sub_self]
      rw [show m%2 = m%2^1 by simp,Nat.testBit_mod_two_pow]; simp
    · rw [decide_eq_false (show ¬ i ≥ n-1 by omega),Nat.mod_eq_of_lt (show i+1 < n by omega),Nat.add_comm 1 i]; simp
  unfold turn
  rw [Nat.testBit_xor,l,Nat.testBit_or,r]; rfl

theorem turn_lt {n m : Nat} (pos : 0 < n) (hm : m < 2^n) : turn n m < 2^n := by
  have a : (m<<<1)%2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have b : m>>>(n-1) < 2^n := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm
  have c : m>>>1 < 2^n := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm
  have d : (m%2)<<<(n-1) < 2^n := by
    rw [Nat.shiftLeft_eq]
    have e : 2^n = 2*2^(n-1) := by
      have := Nat.pow_succ 2 (n-1)
      rw [show (n-1).succ = n by omega] at this; omega
    have f := Nat.two_pow_pos (n-1)
    rcases Nat.mod_two_eq_zero_or_one m with g|g <;> rw [g] <;> omega
  exact Nat.xor_lt_two_pow (Nat.or_lt_two_pow a b) (Nat.or_lt_two_pow hm (Nat.or_lt_two_pow c d))

theorem evol_turn {n m : Nat} (pos : 0 < n) (hm : m < 2^n) : evol (ring n m) 1 = ring n (turn n m) := by
  funext i
  have lo := Int.emod_nonneg i (show (n:Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos i (show (0:Int) < n by omega)
  show rule (ring n m (i-1)) (ring n m i) (ring n m (i+1)) = ring n (turn n m) i
  unfold ring
  rw [turn_bit hm (show (i%n).toNat < n by omega)]
  have a : ((i-1)%n).toNat = ((i%n).toNat+(n-1))%n := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.natCast_emod,Int.natCast_add,Int.toNat_of_nonneg lo,
      Int.emod_add_emod,show i+((n-1:Nat):Int) = i-1+n by omega,Int.add_emod_right]
  have b : ((i+1)%n).toNat = ((i%n).toNat+1)%n := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.natCast_emod,Int.natCast_add,Int.toNat_of_nonneg lo,
      Int.emod_add_emod]; rfl
  rw [a,b]

theorem evol_turns {n m : Nat} (pos : 0 < n) (hm : m < 2^n) (t : Nat) :
    evol (ring n m) t = ring n (turns n t m) := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    show _ = ring n (turns n t (turn n m))
    rw [← ih (turn_lt pos hm),← evol_turn pos hm,Rule30FiniteRoots.evol_add,Nat.add_comm]

/-- From place `k` on, `n` cells of the background are the bits of `m` from `i` on. -/
def Wheel.reads (w : Wheel) (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, i, k => w.bit k == m.testBit i && Wheel.reads w m n (i+1) (w.right k)

/-- The row `m` on a ring of `n` cells is a row of one of the backgrounds `ws`. -/
def shown (ws : List Wheel) (n m : Nat) : Bool :=
  ws.any fun w => decide (n*w.west%w.size = 0) && (List.range w.size).any fun k => w.reads m n 0 k

/-- The set of the numbers in a list, as bits. -/
def mask (l : List Nat) : Nat := l.foldr (fun m a => a ||| 1<<<m) 0

/-- Within `t` ticks the row `m` is in the set `k`. -/
def meets (n k : Nat) : Nat → Nat → Bool
  | 0, m => k.testBit m
  | t+1, m => k.testBit m || meets n k t (turn n m)

/-- Within `t` ticks every row on a ring of `n` cells is one of `known`, and these are rows of the backgrounds `ws`. -/
def settles (ws : List Wheel) (n t : Nat) (known : List Nat) : Bool :=
  known.all (shown ws n) && (List.range (2^n)).all (meets n (mask known) t)

private theorem reads_ok {w : Wheel} (h : w.sound = true) {m n i : Nat} {o : Int} {k : Nat}
    (hk : w.place o 0 i = k) (r : w.reads m n i k = true) (j : Nat) (hj : j < n) :
    w.cell o 0 ((i+j:Nat):Int) = m.testBit (i+j) := by
  induction n generalizing i k j with
  | zero => omega
  | succ n ih =>
    unfold Wheel.reads at r
    rw [Bool.and_eq_true,beq_iff_eq] at r
    cases j with
    | zero => rw [Nat.add_zero,← r.1]; unfold Wheel.cell; rw [hk]
    | succ j =>
      have := ih (i := i+1) (k := w.right k) (by rw [Int.natCast_add,Int.natCast_one,w.place_right h,hk]) r.2 j (by omega)
      rwa [show i+1+j = i+(j+1) by omega] at this

private theorem shown_ok {ws : List Wheel} (hw : ∀ w ∈ ws, w.sound = true) {n m : Nat} (pos : 0 < n)
    (s : shown ws n m = true) : ∃ w ∈ ws, ∃ o, ring n m = w.cell o 0 := by
  unfold shown at s
  rw [List.any_eq_true] at s
  obtain ⟨w,mem,s⟩ := s
  rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at s
  obtain ⟨per,k,hk,r⟩ := s
  have h := hw w mem
  have hk := List.mem_range.mp hk
  refine ⟨w,mem,k,funext fun i => ?_⟩
  have lo := Int.emod_nonneg i (show (n:Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos i (show (0:Int) < n by omega)
  have start : w.place (k:Int) 0 ((0:Nat):Int) = k := by
    unfold Wheel.place
    rw [show (k:Int)+w.tick*((0:Nat):Int)-w.west*((0:Nat):Int) = k by simp,
      Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  have := reads_ok h start r (i%n).toNat (by omega)
  rw [Nat.zero_add] at this
  unfold ring
  rw [← this]
  unfold Wheel.cell Wheel.place
  congr 2
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero per
  have e : (w.west:Int)*i = w.west*((i%n).toNat:Int)+w.size*(q*(i/n)) := by
    have a : i = (i%n)+n*(i/n) := (Int.emod_add_mul_ediv i n).symm
    have b : (n:Int)*w.west = w.size*q := by exact_mod_cast hq
    rw [Int.toNat_of_nonneg lo]
    calc (w.west:Int)*i = w.west*(i%n+n*(i/n)) := by rw [← a]
      _ = w.west*(i%n)+(n*w.west)*(i/n) := by rw [Int.mul_add,← Int.mul_assoc,Int.mul_comm (w.west:Int) n]
      _ = _ := by rw [b,Int.mul_assoc]
  rw [e,show (k:Int)+w.tick*((0:Nat):Int)-(w.west*((i%n).toNat:Int)+w.size*(q*(i/n))) =
    k+w.tick*((0:Nat):Int)-w.west*((i%n).toNat:Int)-w.size*(q*(i/n)) by omega,Int.sub_mul_emod_self_left]

private theorem mask_ok {l : List Nat} {m : Nat} (h : (mask l).testBit m = true) : m ∈ l := by
  induction l with
  | nil => simp [mask] at h
  | cons a l ih =>
    have e : mask (a::l) = mask l ||| 1<<<a := rfl
    rw [e,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rw [h]; exact List.mem_cons_self

private theorem meets_ok {n k t m : Nat} (h : meets n k t m = true) : ∃ s, k.testBit (turns n s m) = true := by
  induction t generalizing m with
  | zero => exact ⟨0,h⟩
  | succ t ih =>
    unfold meets at h
    rw [Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,h⟩
    · obtain ⟨s,hs⟩ := ih h
      exact ⟨s+1,hs⟩

private theorem settles_ok {ws : List Wheel} (hw : ∀ w ∈ ws, w.sound = true) {n t : Nat} {known : List Nat}
    (pos : 0 < n) (s : settles ws n t known = true) {m : Nat} (hm : m < 2^n) :
    ∃ T, ∃ w ∈ ws, ∃ o, evol (ring n m) T = w.cell o 0 := by
  unfold settles at s
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at s
  obtain ⟨T,h⟩ := meets_ok (s.2 m (List.mem_range.mpr hm))
  refine ⟨T,?_⟩
  rw [evol_turns pos hm]
  exact shown_ok hw pos (s.1 _ (mask_ok h))

/-! ### Rows of small spatial period -/

private theorem settles_six : settles settled 6 10 [0,21,42] = true := by decide +kernel

private theorem settles_eight : settles settled 8 16 [0,7,9,14,17,18,19,28,33,34,36,38,49,56,63,66,68,72,76,85,98,111,112,
    119,123,126,131,132,136,137,144,152,159,170,183,187,189,193,196,207,219,221,222,224,231,237,238,243,246,249,
    252] = true := by decide +kernel

private theorem settles_ten : settles settled 10 46 [0,29,58,75,116,150,177,223,231,232,263,300,341,354,393,446,462,464,499,
    526,549,600,623,627,643,682,708,761,786,823,825,833,892,923,924,928,973,998] = true := by decide +kernel

private theorem pack (n : Nat) : ∀ f : Nat → Bool, ∃ m, m < 2^n ∧ ∀ j, j < n → m.testBit j = f j := by
  induction n with
  | zero => intro f; exact ⟨0,by decide,fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro f
    obtain ⟨m,hm,bits⟩ := ih fun j => f (j+1)
    have one : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
    refine ⟨(f 0).toNat+2*m,by rw [Nat.pow_succ]; omega,fun j hj => ?_⟩
    cases j with
    | zero => rw [Nat.testBit_zero]; cases f 0 <;> simp <;> omega
    | succ j => rw [Nat.testBit_succ,show ((f 0).toNat+2*m)/2 = m by omega,bits j (by omega)]

/-- A row of spatial period 1, 2, 3, 4, 5, 6, 8 or 10 runs into one of the backgrounds. -/
private theorem runs_into {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) {e : Int → Bool} (per : ∀ i, e (i+n) = e i) :
    ∃ T, ∃ w ∈ settled, ∃ o, evol e T = w.cell o 0 := by
  have go {L T : Nat} {known : List Nat} (pos : 0 < L) (dvd : n ∣ L) (s : settles settled L T known = true) :
      ∃ T, ∃ w ∈ settled, ∃ o, evol e T = w.cell o 0 := by
    have shift (k : Nat) (i : Int) : e (i+k*L) = e i := by
      obtain ⟨q,rfl⟩ := dvd
      have := periodic_add_mul per (k*q) i
      rwa [show ((k*q:Nat):Int)*(n:Int) = k*((n*q:Nat):Int) by push_cast; rw [Int.mul_assoc,Int.mul_comm (q:Int) n]]
        at this
    obtain ⟨m,hm,bits⟩ := pack L fun j => e j
    have row : e = ring L m := by
      funext i
      have lo := Int.emod_nonneg i (show (L:Int) ≠ 0 by omega)
      have up := Int.emod_lt_of_pos i (show (0:Int) < L by omega)
      have q := Int.emod_add_mul_ediv i L
      unfold ring
      rw [bits _ (by omega),Int.toNat_of_nonneg lo]
      by_cases c : 0 ≤ i/L
      · have := shift (i/L).toNat (i%L)
        rw [Int.toNat_of_nonneg c,Int.mul_comm,q] at this; exact this
      · have := shift (-(i/L)).toNat i
        rw [Int.toNat_of_nonneg (by omega),Int.neg_mul,Int.mul_comm] at this
        rw [← this]; congr 1; omega
    obtain ⟨T,w,mem,o,eq⟩ := settles_ok settled_sound pos s hm
    exact ⟨T,w,mem,o,by rw [row,eq]⟩
  rcases hn with h|h|h
  · exact go (by decide) h settles_six
  · exact go (by decide) h settles_eight
  · exact go (by decide) h settles_ten

theorem repeats_later (S : Nat) (i : Int) : Repeats (evol y S) i ↔ Repeats y i := by
  constructor
  · rintro ⟨T,P,pos,h⟩
    refine ⟨S+T,P,pos,fun t ht => ?_⟩
    have := h (t-S) (by omega)
    simp only [Rule30FiniteRoots.evol_add] at this
    rwa [show S+(t-S+P) = t+P by omega,show S+(t-S) = t by omega] at this
  · rintro ⟨T,P,pos,h⟩
    refine ⟨T,P,pos,fun t ht => ?_⟩
    simp only [Rule30FiniteRoots.evol_add]
    rw [← Nat.add_assoc]
    exact h (S+t) (by omega)

theorem two_later (S : Nat) : TwoRepeat (evol y S) ↔ TwoRepeat y := by
  unfold TwoRepeat
  simp only [repeats_later]

private theorem far_west {y e : Int → Bool} {b : Int} (west : ∀ i, i < b → y i = e i) (T : Nat) (i : Int) (hi : i < b-T) :
    evol y T i = evol e T i := by
  have := Rule30ZeroBoundaryBarriers.evol_local_le (x := e) (x' := y) (d := 0) (b := b-1)
    (fun p hp => by rw [Int.add_zero]; exact west p (by omega)) T i (by omega)
  rwa [Int.add_zero] at this

private theorem restored_later {w : Wheel} (h : w.sound = true) {o : Int} {y e : Int → Bool} {T : Nat}
    (eq : evol e T = w.cell o 0) (r : Restored w o (evol y T)) (c : Int) :
    ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  obtain ⟨S,hS⟩ := r c
  refine ⟨T+S,fun t ht i hi => ?_⟩
  have := hS (t-T) (by omega) i hi
  rw [Rule30FiniteRoots.evol_add,show T+(t-T) = t by omega] at this
  rw [this,← w.evol_cell h,← eq,Rule30FiniteRoots.evol_add,show T+(t-T) = t by omega]

/-- **Two columns or all.** The row `e` repeats in space with period 1, 2, 3, 4, 5, 6, 8 or 10, and `y` is `e` far to
the west. Nothing is assumed about the rest of `y`. If two columns of its history repeat, then every column repeats,
and every half-line becomes and stays the undisturbed history of `e`. -/
theorem two_columns {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) {y e : Int → Bool} (per : ∀ i, e (i+n) = e i) {b : Int}
    (west : ∀ i, i < b → y i = e i) (two : TwoRepeat y) :
    (∀ i, Repeats y i) ∧ ∀ c, ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  obtain ⟨T,w,mem,o,eq⟩ := runs_into hn per
  have sound := settled_sound w mem
  have far : ∀ i, i < b-T → evol y T i = w.cell o 0 i := fun i hi => by rw [far_west west T i hi,eq]
  have two := (two_later T).mpr two
  refine ⟨fun i => (repeats_later T i).mp (two_force_all sound (settled_lead w mem) far two i),fun c => ?_⟩
  by_cases ne : ∃ i, evol y T i ≠ w.cell o 0 i
  · rcases restored_or_west sound (settled_lead w mem) far ne with r|⟨s,d,r⟩
    · exact restored_later sound eq r c
    · exact absurd two (r.not_two sound far)
  · have all : evol y T = evol e T := by
      rw [eq]; funext i; exact Classical.byContradiction fun c => ne ⟨i,c⟩
    refine ⟨T,fun t ht i _ => ?_⟩
    rw [show t = T+(t-T) by omega,← Rule30FiniteRoots.evol_add,all,Rule30FiniteRoots.evol_add]

/-- Rows that agree far to the east and have equal successors are equal. -/
private theorem same_before {x e : Int → Bool} {r : Int} (east : ∀ i, r < i → x i = e i) (T : Nat)
    (h : evol x T = evol e T) : x = e := by
  induction T with
  | zero => exact h
  | succ T ih =>
    refine ih (funext fun i => ?_)
    have far := east_cone east T
    have back : ∀ k : Nat, ∀ i, r+T-k < i → evol x T i = evol e T i := by
      intro k
      induction k with
      | zero => intro i hi; exact far i (by simpa using hi)
      | succ k ihk =>
        intro i hi
        by_cases c : r+T-k < i
        · exact ihk i c
        · have a := left_cell (y := x) T (i+1)
          have b := left_cell (y := e) T (i+1)
          rw [Int.add_sub_cancel] at a b
          rw [a,b,h,ihk (i+1) (by omega),ihk (i+1+1) (by omega)]
    exact back (r+T-i+1).toNat i (by omega)

/-- **A background that runs into the checkerboard.** If some row of the history of `e` alternates and `y` is `e` far to
the west, then every column of the history of `y` becomes constant, whatever stands to the east. -/
theorem all_constant {y e : Int → Bool} {T : Nat} (alt : ∀ i, evol e T (i+1) = !evol e T i) {b : Int}
    (west : ∀ i, i < b → y i = e i) (i : Int) : ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c := by
  have sound : checker.sound = true := by decide +kernel
  have row : ∃ o, evol e T = checker.cell o 0 := by
    have cells (o i : Int) : checker.cell o 0 i = decide ((o-i)%2 = 0) := by
      unfold Wheel.cell Wheel.place
      show checker.bit ((o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*i)%((2:Nat):Int)).toNat = _
      rw [show o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*i = o-i by omega]
      rcases (show (o-i)%2 = 0 ∨ (o-i)%2 = 1 by omega) with h|h
      · rw [show ((2:Nat):Int) = 2 from rfl,h]; rfl
      · rw [show ((2:Nat):Int) = 2 from rfl,h]; rfl
    have up (k : Nat) : evol e T k = bif k%2 == 0 then evol e T 0 else !evol e T 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Int.natCast_succ,alt,ih]
        rcases Nat.mod_two_eq_zero_or_one k with h|h
        · rw [h,show (k+1)%2 = 1 by omega]; rfl
        · rw [h,show (k+1)%2 = 0 by omega]; simp
    have down (k : Nat) : evol e T (-k) = bif k%2 == 0 then evol e T 0 else !evol e T 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have := alt (-((k+1:Nat):Int))
        rw [show -((k+1:Nat):Int)+1 = -(k:Int) by omega,ih] at this
        rcases Nat.mod_two_eq_zero_or_one k with h|h
        · rw [h] at this
          rw [show (k+1)%2 = 1 by omega]
          exact (by simpa using congrArg (!·) this : (!evol e T 0) = _).symm
        · rw [h] at this
          rw [show (k+1)%2 = 0 by omega]
          exact (by simpa using congrArg (!·) this : evol e T 0 = _).symm
    have all (i : Int) : evol e T i = bif i%2 == 0 then evol e T 0 else !evol e T 0 := by
      rcases Int.eq_nat_or_neg i with ⟨k,rfl|rfl⟩
      · rw [up k]
        rcases Nat.mod_two_eq_zero_or_one k with h|h
        · rw [h,show (k:Int)%2 = 0 by omega]; rfl
        · rw [h,show (k:Int)%2 = 1 by omega]; rfl
      · rw [down k]
        rcases Nat.mod_two_eq_zero_or_one k with h|h
        · rw [h,show (-(k:Int))%2 = 0 by omega]; rfl
        · rw [h,show (-(k:Int))%2 = 1 by omega]; rfl
    cases c : evol e T 0
    · refine ⟨1,funext fun i => ?_⟩
      rw [all,cells,c]
      rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
      · rw [h,show (1-i)%2 = 1 by omega]; rfl
      · rw [h,show (1-i)%2 = 0 by omega]; rfl
    · refine ⟨0,funext fun i => ?_⟩
      rw [all,cells,c]
      rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
      · rw [h,show (0-i)%2 = 0 by omega]; rfl
      · rw [h,show (0-i)%2 = 1 by omega]; rfl
  obtain ⟨o,eq⟩ := row
  have far : ∀ i, i < b-T → evol y T i = checker.cell o 0 i := fun i hi => by rw [far_west west T i hi,eq]
  obtain ⟨S,hS⟩ := always_restored sound (by decide) (by decide +kernel) far i
  refine ⟨T+S,checker.cell o 0 i,fun t ht => ?_⟩
  have := hS (t-T) (by omega) i (Int.le_refl _)
  rw [Rule30FiniteRoots.evol_add,show T+(t-T) = t by omega] at this
  rw [this]
  unfold Wheel.cell Wheel.place
  rw [show checker.tick = 0 from rfl]; simp

/-- A history without an alternating row does not run into the checkerboard. -/
private theorem lead_of_free {e : Int → Bool} (free : ∀ T, ∃ i, evol e T (i+1) = evol e T i) {T : Nat} {w : Wheel}
    (mem : w ∈ settled) {o : Int} (eq : evol e T = w.cell o 0) : w.unit < w.lead := by
  rcases settled_ends w mem with lead|rfl
  · exact lead
  · obtain ⟨i,hi⟩ := free T
    rw [eq] at hi
    refine absurd hi ?_
    unfold Wheel.cell Wheel.place
    show ¬ checker.bit ((o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*(i+1))%((2:Nat):Int)).toNat =
      checker.bit ((o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*i)%((2:Nat):Int)).toNat
    rw [show o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*(i+1) = o-i-1 by omega,
      show o+((0:Nat):Int)*((0:Nat):Int)-((1:Nat):Int)*i = o-i by omega]
    rcases (show (o-i)%2 = 0 ∨ (o-i)%2 = 1 by omega) with h|h
    · rw [show ((2:Nat):Int) = 2 from rfl,h,show (o-i-1)%2 = 1 by omega]; decide
    · rw [show ((2:Nat):Int) = 2 from rfl,h,show (o-i-1)%2 = 0 by omega]; decide

/-- After a finite change of a background without alternating rows the first disagreement moves west from some tick on. -/
private theorem change_west {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) {y e : Int → Bool} (per : ∀ i, e (i+n) = e i)
    {l r : Int} (west : ∀ i, i < l → y i = e i) (east : ∀ i, r < i → y i = e i) (ne : ∃ i, y i ≠ e i)
    (free : ∀ T, ∃ i, evol e T (i+1) = evol e T i) :
    ∃ T w o s d, w.sound = true ∧ evol e T = w.cell o 0 ∧ West w o (evol y T) s d := by
  obtain ⟨T,w,mem,o,eq⟩ := runs_into hn per
  have n' : ∃ i, evol y T i ≠ w.cell o 0 i := by
    apply Classical.byContradiction
    intro none
    obtain ⟨i,hi⟩ := ne
    refine hi (congrFun (same_before east T (funext fun i => ?_)) i)
    rw [eq]
    exact Classical.byContradiction fun c => none ⟨i,c⟩
  have sound := settled_sound w mem
  obtain ⟨d,f⟩ := exists_first (b := l-T) (fun i hi => by rw [far_west west T i hi,eq]) n'
  obtain ⟨s,d,_,_,g⟩ := finite_west sound (lead_of_free free mem eq) f.1 f.2 (r := r+T)
    fun i hi => by rw [east_cone east T i hi,eq]
  exact ⟨T,w,o,s,d,sound,eq,g⟩

/-- **Jen's theorem on a row of small spatial period.** The row `e` repeats in space with period 1, 2, 3, 4, 5, 6, 8 or
10, and `y` differs from it in finitely many cells, at least one. Then at most one column of the history of `y`
repeats, unless `e` runs into the checkerboard; then every column becomes constant. -/
theorem one_column {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) {y e : Int → Bool} (per : ∀ i, e (i+n) = e i) {l r : Int}
    (west : ∀ i, i < l → y i = e i) (east : ∀ i, r < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ((∀ T, ∃ i, evol e T (i+1) = evol e T i) → ¬ TwoRepeat y) ∧
    ((∃ T, ∀ i, evol e T (i+1) = !evol e T i) → ∀ i, ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c) := by
  refine ⟨fun free two => ?_,fun ⟨T,alt⟩ => all_constant alt west⟩
  obtain ⟨T,w,o,s,d,sound,eq,g⟩ := change_west hn per west east ne free
  exact g.not_two sound (b := l-T) (fun i hi => by rw [far_west west T i hi,eq]) ((two_later T).mpr two)

/-- **No localized structure.** In the same setting, on a background that does not run into the checkerboard, the
changed stretch gets wider than `t+W` for every `W`: from some tick on there are two changed cells at least that far
apart. -/
theorem spreads {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) {y e : Int → Bool} (per : ∀ i, e (i+n) = e i) {l r : Int}
    (west : ∀ i, i < l → y i = e i) (east : ∀ i, r < i → y i = e i) (ne : ∃ i, y i ≠ e i)
    (free : ∀ T, ∃ i, evol e T (i+1) = evol e T i) (W : Nat) :
    ∃ S, ∀ t, S ≤ t → ∃ a b : Int, evol y t a ≠ evol e t a ∧ evol y t b ≠ evol e t b ∧ a+t+W ≤ b := by
  obtain ⟨T,w,o,s,d,sound,eq,g⟩ := change_west hn per west east ne free
  have last : ∃ R, y R ≠ e R ∧ ∀ i, R < i → y i = e i := by
    have go : ∀ k : Nat, (∀ i, r-k < i → y i = e i) ∨ ∃ R, y R ≠ e R ∧ ∀ i, R < i → y i = e i := by
      intro k
      induction k with
      | zero => exact Or.inl fun i hi => east i (by omega)
      | succ k ih =>
        rcases ih with h|h
        · by_cases c : y (r-k) = e (r-k)
          · refine Or.inl fun i hi => ?_
            by_cases q : i = r-k
            · rw [q]; exact c
            · exact h i (by omega)
          · exact Or.inr ⟨r-k,c,h⟩
        · exact Or.inr h
    obtain ⟨i,hi⟩ := ne
    rcases go (r-i+1).toNat with h|h
    · have : i ≤ r := Classical.byContradiction fun c => hi (east i (by omega))
      exact absurd (h i (by omega)) hi
    · exact h
  obtain ⟨R,hR,rest⟩ := last
  have edge (t : Nat) : evol y t (R+t) ≠ evol e t (R+t) := by
    have := (Rule30EtherExpansion.defect_right_edge_iter t e y R ⟨by
      unfold Rule30EtherExpansion.defect
      revert hR; cases y R <;> cases e R <;> simp,fun i hi => by
      unfold Rule30EtherExpansion.defect; rw [rest i hi,Bool.xor_self]⟩).1
    intro same
    unfold Rule30EtherExpansion.defect at this
    rw [same,Bool.xor_self] at this
    exact Bool.noConfusion this
  refine ⟨T+s+(w.unit*(d-R+W)+w.slack true).toNat,fun t ht => ?_⟩
  obtain ⟨a,f,le⟩ := g (t-T-s)
  refine ⟨a,R+t,?_,edge t,?_⟩
  · have := f.2
    rwa [Rule30FiniteRoots.evol_add,show T+(s+(t-T-s)) = t by omega,← w.evol_cell sound,← eq,
      Rule30FiniteRoots.evol_add,show T+(s+(t-T-s)) = t by omega] at this
  · have pos : (0:Int) < w.unit := by have := (w.sound_size sound).2.2; omega
    have big : w.unit*(a+W) ≤ w.unit*R := by
      have e1 : (w.unit:Int)*(d-R+W) = w.unit*d-w.unit*R+w.unit*W := by rw [Int.mul_add,Int.mul_sub]
      rw [Int.mul_add]; omega
    have := Int.le_of_mul_le_mul_left big pos
    omega

/-- On white and on the row 1000 every disagreement moves west, whatever stands to the east. -/
theorem white_four : white.westward = true ∧ four.westward = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Fronts

module

public import Rows

/-! Changes that leave a half-line as it was: spatial periods 7 and 11. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Fronts
open Rule30Jen Rule30Realization Rule30SuperluminalWaves Rule30TwoColumns

/-- The next window of `W` cells east of column 0. Column 0 holds the lowest bit of `r`, the window is `v`, and `z` is
the cell after it. -/
def slide (W r v z : Nat) : Nat :=
  ((r%2+2*(v+2^W*z)) ^^^ ((v+2^W*z) ||| (v+2^W*z)>>>1))%2^W

/-- All windows that can follow those in a list. -/
def slides (W r : Nat) : List Nat → List Nat
  | [] => []
  | v :: l => ((slides W r l).insert (slide W r v 1)).insert (slide W r v 0)

/-- Column 0 turns as on the undisturbed row `r`. -/
def quiet (r : Nat) (l : List Nat) : Bool := l.all fun v => r%2 == 1 || v%2 == r/2%2

/-- Follow the undisturbed row and the list of windows for some ticks while column 0 stays undisturbed. -/
def follow (n W : Nat) : Nat → Nat × List Nat → Option (Nat × List Nat)
  | 0, s => some s
  | t+1, s => bif quiet s.1 s.2 then follow n W t (turn n s.1,slides W s.1 s.2) else none

/-- From the row `m` and the window `v` column 0 stays undisturbed for `a` ticks, and then for rounds of `p` ticks. -/
def stands (n W a p m v : Nat) : Bool :=
  match follow n W a (m,[v]) with
  | none => false
  | some s => match follow n W p s with
    | none => false
    | some u => u.1 == s.1 && u.2.all s.2.contains

variable {n W : Nat} {x : Int → Bool}

/-- The row `x` is the row `r` up to column 0, and its next `W` cells are one of the windows. -/
private def Stand (n W : Nat) (x : Int → Bool) (s : Nat × List Nat) : Prop :=
  s.1 < 2^n ∧ (∀ i, i ≤ 0 → x i = ring n s.1 i) ∧ ∃ v ∈ s.2, v < 2^W ∧ ∀ i : Nat, i < W → x (1+i) = v.testBit i

private theorem slide_bit {r v z i : Nat} (hi : i < W) (hz : z < 2) (f : Nat → Bool)
    (h0 : f 0 = decide (r%2 = 1)) (h1 : ∀ j, j < W → f (j+1) = v.testBit j) (hv : ∀ j, W ≤ j → v.testBit j = false)
    (h2 : f (W+1) = decide (z = 1)) : (slide W r v z).testBit i = rule (f i) (f (i+1)) (f (i+2)) := by
  have lt : v < 2^W := Nat.lt_pow_two_of_testBit v hv
  have big (j : Nat) (hj : j ≤ W) : (v+2^W*z).testBit j = f (j+1) := by
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add z lt]
    by_cases c : j < W
    · rw [ite_eq_left c,h1 j c]
    · rw [ite_eq_right c,show j = W by omega,Nat.sub_self,h2]
      rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> rfl
  have low : (r%2+2*(v+2^W*z)).testBit i = f i := by
    cases i with
    | zero => rw [Nat.testBit_zero,h0]; congr 1; exact propext ⟨fun _ => by omega,fun _ => by omega⟩
    | succ i => rw [Nat.testBit_succ,show (r%2+2*(v+2^W*z))/2 = v+2^W*z by omega,big i (by omega)]
  unfold slide
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    low,big i (by omega),Nat.add_comm 1 i,big (i+1) (by omega)]
  rfl

private theorem slides_mem {r v z : Nat} {l : List Nat} (h : v ∈ l) (hz : z < 2) : slide W r v z ∈ slides W r l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    unfold slides
    rw [List.mem_insert_iff,List.mem_insert_iff]
    rcases List.mem_cons.mp h with rfl|h
    · rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih h))

private theorem slide_lt (r v z : Nat) : slide W r v z < 2^W := Nat.mod_lt _ (Nat.two_pow_pos W)

private theorem stand_next (hn : 2 ≤ n) (hW : 0 < W) {s : Nat × List Nat} (q : quiet s.1 s.2 = true) (h : Stand n W x s) :
    Stand n W (evol x 1) (turn n s.1,slides W s.1 s.2) := by
  obtain ⟨hm,west,v,mem,lt,win⟩ := h
  have zero : ring n s.1 0 = decide (s.1%2 = 1) := by unfold ring; rw [Int.zero_emod]; exact Nat.testBit_zero _
  have one : ring n s.1 1 = decide (s.1/2%2 = 1) := by
    unfold ring
    rw [Int.emod_eq_of_lt (by decide) (by omega),show (1:Int).toNat = 0+1 from rfl,Nat.testBit_succ]
    exact Nat.testBit_zero _
  have turned (i : Int) : ring n (turn n s.1) i = rule (ring n s.1 (i-1)) (ring n s.1 i) (ring n s.1 (i+1)) :=
    (congrFun (evol_turn (by omega) hm) i).symm
  refine ⟨turn_lt (by omega) hm,fun i hi => ?_,?_⟩
  · show rule (x (i-1)) (x i) (x (i+1)) = _
    rw [turned,west _ (by omega),west _ hi]
    by_cases c : i = 0
    · subst c
      have a := List.all_eq_true.mp q v mem
      have b := win 0 hW
      rw [Nat.testBit_zero] at b
      have b : x (0+1) = decide (v%2 = 1) := b
      rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at a
      rw [b,show (0:Int)+1 = 1 from rfl,one,zero]
      rcases a with a|a
      · rw [a]; unfold rule; simp
      · rw [a]
    · rw [west _ (by omega)]
  · obtain ⟨z,hz,e⟩ : ∃ z, z < 2 ∧ x (1+(W:Int)) = decide (z = 1) := by
      cases x (1+(W:Int))
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    refine ⟨slide W s.1 v z,slides_mem mem hz,slide_lt _ _ _,fun i hi => ?_⟩
    rw [slide_bit hi hz (fun j => x j) (by show x 0 = _; rw [west 0 (Int.le_refl _),zero])
      (fun j hj => by show x ((j+1:Nat):Int) = _; rw [← win j hj]; congr 1; omega)
      (fun j hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hj)))
      (by show x ((W+1:Nat):Int) = _; rw [← e]; congr 1; omega)]
    show rule (x (1+(i:Int)-1)) (x (1+(i:Int))) (x (1+(i:Int)+1)) = _
    rw [show 1+(i:Int)-1 = i by omega,show 1+(i:Int) = ((i+1:Nat):Int) by omega,
      show ((i+1:Nat):Int)+1 = ((i+2:Nat):Int) by omega]

private theorem follow_ok (hn : 2 ≤ n) (hW : 0 < W) {k : Nat} {s u : Nat × List Nat} (f : follow n W k s = some u)
    (h : Stand n W x s) : Stand n W (evol x k) u ∧ u.1 = turns n k s.1 ∧
      ∀ t, t ≤ k → ∀ i, i ≤ 0 → evol x t i = ring n (turns n t s.1) i := by
  induction k generalizing s x with
  | zero =>
    have e : s = u := Option.some.inj f
    subst e
    refine ⟨h,rfl,fun t ht i hi => ?_⟩
    rw [show t = 0 by omega]; exact h.2.1 i hi
  | succ k ih =>
    unfold follow at f
    cases q : quiet s.1 s.2
    · rw [q] at f; exact nomatch f
    · rw [q] at f
      obtain ⟨a,b,c⟩ := ih f (stand_next hn hW q h)
      rw [Rule30FiniteRoots.evol_add,Nat.add_comm 1 k] at a
      refine ⟨a,b,fun t ht i hi => ?_⟩
      cases t with
      | zero => exact h.2.1 i hi
      | succ t =>
        have := c t (by omega) i hi
        rwa [Rule30FiniteRoots.evol_add,Nat.add_comm 1 t] at this

/-- **A standing front.** If the check `stands` passes, then a row that is undisturbed up to column 0, with the window
`v` next to it and any cells after that, leaves column 0 and every column west of it undisturbed for ever, and the
undisturbed row returns after `p` ticks. -/
theorem held (hn : 2 ≤ n) (hW : 0 < W) {a p m v : Nat} (pos : 0 < p) (s : stands n W a p m v = true) (hm : m < 2^n)
    (hv : v < 2^W) (west : ∀ i, i ≤ 0 → x i = ring n m i) (win : ∀ i : Nat, i < W → x (1+i) = v.testBit i) :
    (∀ t i, i ≤ 0 → evol x t i = ring n (turns n t m) i) ∧ ∀ t, a ≤ t → turns n (t+p) m = turns n t m := by
  have start : Stand n W x (m,[v]) := ⟨hm,west,v,List.mem_cons_self,hv,win⟩
  have add (i j k : Nat) : turns n (i+j) k = turns n j (turns n i k) := by
    induction i generalizing k with
    | zero => rw [Nat.zero_add]; rfl
    | succ i ih => rw [Nat.succ_add]; exact ih _
  unfold stands at s
  split at s
  · exact nomatch s
  · rename_i u hu
    split at s
    · exact nomatch s
    · rename_i w hw
      rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at s
      obtain ⟨b,e,first⟩ := follow_ok hn hW hu start
      have loop (k : Nat) : Stand n W (evol x (a+k*p)) u := by
        induction k with
        | zero => rw [Nat.zero_mul]; exact b
        | succ k ih =>
          obtain ⟨⟨c,d,v,mem,rest⟩,_,_⟩ := follow_ok hn hW hw ih
          rw [Rule30FiniteRoots.evol_add,Nat.add_assoc,← Nat.succ_mul] at d rest
          refine ⟨by rw [← s.1]; exact c,by rw [← s.1]; exact d,v,?_,rest⟩
          exact List.contains_iff_mem.mp (s.2 v mem)
      have back : turns n p u.1 = u.1 := by rw [← (follow_ok hn hW hw b).2.1,s.1]
      have rows (k : Nat) : turns n (k*p) u.1 = u.1 := by
        induction k with
        | zero => rw [Nat.zero_mul]; rfl
        | succ k ih => rw [Nat.succ_mul,add,ih,back]
      refine ⟨fun t i hi => ?_,fun t ht => ?_⟩
      · by_cases c : t ≤ a
        · exact first t c i hi
        · have l := (follow_ok hn hW hw (loop ((t-a)/p))).2.2 ((t-a)%p) (Nat.le_of_lt (Nat.mod_lt _ pos)) i hi
          have r := Nat.div_add_mod (t-a) p
          rw [Nat.mul_comm] at r
          rw [Rule30FiniteRoots.evol_add,show a+(t-a)/p*p+(t-a)%p = t by omega] at l
          rw [l,← rows ((t-a)/p),← add,e,← add,show a+((t-a)/p*p+(t-a)%p) = t by omega]
      · rw [show t+p = a+(p+(t-a)) by omega,add,← e,add,back,e,← add,show a+(t-a) = t by omega]

/-! ### Spatial periods 7 and 11 -/

private theorem fails_of {L W a p m v n : Nat} (dvd : L ∣ n) (hL : 2 ≤ L) (hW : 8 ≤ W) (pos : 0 < p)
    (s : stands L W a p m v = true) (hm : m < 2^L) (hv : v < 2^W)
    (same : ∀ i, i < W → i < 4 ∨ 7 < i → v.testBit i = m.testBit ((i+1)%L)) (ne : v.testBit 4 ≠ m.testBit (5%L))
    (two : ∃ b c, a ≤ b ∧ a ≤ c ∧ turns L b m%2 ≠ turns L c m%2) :
    ∃ y e : Int → Bool, (∀ i, e (i+n) = e i) ∧ (∀ i, i < 5 → y i = e i) ∧ (∀ i, 8 < i → y i = e i) ∧ y 5 ≠ e 5 ∧
      TwoRepeat y ∧ ¬ ∀ i, ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c := by
  let y : Int → Bool := fun i => bif decide (1 ≤ i ∧ i ≤ W) then v.testBit (i-1).toNat else ring L m i
  have inside (i : Nat) (hi : i < W) : y (1+i) = v.testBit i := by
    show (bif decide (1 ≤ 1+(i:Int) ∧ 1+(i:Int) ≤ W) then v.testBit (1+(i:Int)-1).toNat else _) = _
    rw [decide_eq_true (show 1 ≤ 1+(i:Int) ∧ 1+(i:Int) ≤ W by omega),Bool.cond_true]; congr 1; omega
  have outside (i : Int) (hi : i < 1 ∨ W < i) : y i = ring L m i := by
    show (bif decide (1 ≤ i ∧ i ≤ W) then v.testBit (i-1).toNat else _) = _
    rw [decide_eq_false (show ¬ (1 ≤ i ∧ i ≤ W) by omega),Bool.cond_false]
  have cell (i : Nat) : ring L m (1+i) = m.testBit ((i+1)%L) := by
    unfold ring; congr 1
    rw [show 1+(i:Int) = ((i+1:Nat):Int) by omega,← Int.natCast_emod]; rfl
  have old (i : Int) (hi : i < 5 ∨ 8 < i) : y i = ring L m i := by
    by_cases c : i < 1 ∨ W < i
    · exact outside i c
    · obtain ⟨k,rfl⟩ : ∃ k : Nat, i = 1+k := ⟨(i-1).toNat,by omega⟩
      rw [inside k (by omega),cell,same k (by omega) (by omega)]
  obtain ⟨keep,turn_back⟩ := held hL (by omega) pos s hm hv (fun i hi => outside i (by omega)) inside
  have col (i : Int) (hi : i ≤ 0) : Repeats y i := ⟨a,p,pos,fun t ht => by
    show evol y (t+p) i = evol y t i
    rw [keep _ i hi,keep _ i hi,turn_back t ht]⟩
  refine ⟨y,ring L m,fun i => ?_,fun i hi => old i (Or.inl hi),fun i hi => old i (Or.inr hi),?_,
    ⟨0,-1,by decide,col _ (by decide),col _ (by decide)⟩,fun all => ?_⟩
  · obtain ⟨k,rfl⟩ := dvd
    unfold ring; rw [Int.natCast_mul,Int.add_mul_emod_self_left]
  · have a := inside 4 (by omega)
    have b := cell 4
    rw [show (1:Int)+((4:Nat):Int) = 5 from rfl] at a b
    rw [a,b]; exact ne
  · obtain ⟨S,c,h⟩ := all 0
    obtain ⟨b,d,hb,hd,ne⟩ := two
    have far (b : Nat) (hb : a ≤ b) (k : Nat) : turns L (b+k*p) m = turns L b m := by
      induction k with
      | zero => rw [Nat.zero_mul]; rfl
      | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,turn_back _ (by omega),ih]
    have bit (b : Nat) (hb : a ≤ b) : decide (turns L b m%2 = 1) = c := by
      have big : S ≤ b+S*p := by have := Nat.le_mul_of_pos_right S pos; omega
      have := h (b+S*p) big
      rw [keep _ 0 (Int.le_refl _),far b hb] at this
      rw [← this]; unfold ring; rw [Int.zero_emod]; exact (Nat.testBit_zero _).symm
    have eq := (bit b hb).trans (bit d hd).symm
    rw [decide_eq_decide] at eq
    omega

/-- **Spatial periods 7 and 11.** For every multiple of 7 or 11 there is a row of that spatial period and a change of
it inside the four cells 5 to 8, after which two columns repeat and not every column becomes constant. -/
theorem seven_eleven {n : Nat} (hn : 7 ∣ n ∨ 11 ∣ n) :
    ∃ y e : Int → Bool, (∀ i, e (i+n) = e i) ∧ (∀ i, i < 5 → y i = e i) ∧ (∀ i, 8 < i → y i = e i) ∧ y 5 ≠ e 5 ∧
      TwoRepeat y ∧ ¬ ∀ i, ∃ (S : Nat) (c : Bool), ∀ t, S ≤ t → evol y t i = c := by
  rcases hn with h|h
  · exact fails_of (W := 13) (a := 17) (p := 8) (m := 67) (v := 4337) h (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
      ⟨18,17,by decide,by decide,by decide +kernel⟩
  · exact fails_of (W := 20) (a := 24) (p := 17) (m := 1766) (v := 760771) h (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
      ⟨26,24,by decide,by decide,by decide +kernel⟩

end Ruliology.CellularAutomata.Rule30Fronts

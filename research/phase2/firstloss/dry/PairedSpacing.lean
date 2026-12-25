import Ruliology.CellularAutomata.Rule30ClockPhasePairs
import Ruliology.CellularAutomata.Rule30FirstLossBounds

/-! Consecutive pairs after a first clock loss. The rank certificate checks all
4096 pairs of six-bit words and both inputs. See rank.py for generation. -/
namespace Ruliology.CellularAutomata.Rule30PairedSpacing
open Rule30AgedLeftDiagonals Rule30RelaxedWindows Rule30ClockPhasePairs
open Rule30RootedWhiteReturns (Column)
open Rule30FirstLossBounds (firstLoss_gap_ge_21_of_pos)
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private structure Side where
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool

private def idx (x : Side) : Nat :=
  x.c.toNat + 2*x.d.toNat + 4*x.e.toNat + 8*x.f.toNat + 16*x.g.toNat + 32*x.h.toNat

private def next (x : Side) (b : Bool) : Side :=
  ⟨!b, !(x.c || x.d), x.c ^^ (x.d || x.e), x.d ^^ (x.e || x.f),
    x.e ^^ (x.f || x.g), x.f ^^ (x.g || x.h)⟩

private def seven (x : Side) (b : Bool) : Bool :=
  (!b && !x.c) || (!x.c && x.d && !x.e) || (!x.d && x.e && !x.f) || (!x.e && x.f && !x.g)

private def eight (x : Side) (b : Bool) : Bool :=
  seven x b || (!x.f && x.g && !x.h)

private def table : Nat :=
0x2000400020001000000080002000300020004000000030000000800020003101010300010100010100080001010201010103000100020101000800010102001080102000801010104000200080102010801020005000201040002000801022080201000802000205000100080201020802010006000102050001000802010000100080001000100000006000100080001000300000007000000060001000810101080001010001010005000101080100010200010006010100050001010800301080100010801080100010001030103010801000100010801000100010301402080000010800080200000002040004000800000200000802000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010801010001010101080001000101010101010100080001010800010001010120802000001020002080000000202000200020000080000020800000002020000001000800010001000000080001000300010002000000080000000800010003101010800010100010100080001010201000101000100080101000800010102000010001000100010000000100010001000100010000000100000001000100011010100000101000101000000010100010001000001000001010000000101000000200080002000100000008000200030002000800000003000000080002000310101080001010001010008000101020101010800010002010100080001010200005000200080001000000020004000200050002000000020000000200040002104010100080100010100010003010101040101000100010101000100030101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080105010001080108010001000104010801050100010001080100010001040180206000001080008020000000205000800060000020000080200000002050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080102000301010103000200030102010801020008000201030002000301022080201000202000204000100030201020802010008000102040001000302010000100050001000100000005000100040001000200000008000000050001000410101040001010001010004000101030100010100010008010100040001010300201080100010301020000010001030102010801000000010200000100010301301080000010400030100000001040003000800000100000301000000010400000020004000200010000000800020003000200040000000300000008000200031010103000101000101000800010102010101030001000201010008000101020010801010001010101040001000801010101010100080001010400010008010120802000001020002050000000802000200020000080000020500000008020000001000800010001000000060001000800010003000000080000000600010008101010800010100010100050001010801000102000100080101000500010108003010201000102010801000100010201030102010001000108010001000102014020300000103000802000000020300040003000002000008020000000203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000200080001000000020008000200080002000000020000000200080002105010100080100010100010008010101080101000100010101000100080101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010106010001080101000001000108010101080100000001010000010001080120107000001080002010000000108000200080000010000020100000001080000002000800020001000000080002000300020008000000030000000800020003101010800010100010100080001010201010108000100020101000800010102000050002000800010000000200040002000500020000000200000002000400021040101000801000101000100030101010401010001000101010001000301010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801050100010801080100010001040108010501000100010801000100010401802060000010800080200000002050008000600000200000802000000020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010801020003010101030002000301020108010200080002010300020003010220802010002020002040001000302010208020100080001020400010003020100001000500010001000000050001000400010002000000080000000500010004101010400010100010100040001010301000101000100080101000400010103002010801000103010200000100010301020108010000000102000001000103013010800000104000301000000010400030008000001000003010000000104000

private def rank (x y : Side) : Nat := (table >>> (4*(idx x + 64*idx y))) &&& 15
private def check (x y : Side) (b : Bool) : Prop :=
  let u := next x b
  let v := next y (!b)
  let r := rank x y
  let s := rank u v
  r ≤ s ∧ (r = s → r = 8 ∨ x.c ≠ b) ∧
  (r = 8 →
    (seven x b = false → seven y (!b) = false →
        ∀ c : Bool, (seven u c || seven v (!c)) = true) ∧
    (eight x b = false → eight y (!b) = false →
        ∀ c d : Bool, (eight (next u c) d || eight (next v (!c)) (!d)) = true))

private theorem cert :
    ∀ a b c d e f g h i j k l m : Bool, check ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ m := by
  unfold check
  decide +kernel

private theorem checked (x y : Side) (b : Bool) : check x y b := by
  cases x; cases y; apply cert

private def side (d : Nat → Column) (a t : Nat) : Side :=
  ⟨d (a+3) t, d (a+4) t, d (a+5) t, d (a+6) t, d (a+7) t, d (a+8) t⟩

private theorem update {d : Nat → Column} (hd : Recurrence d) {a : Nat}
    (black : ∀ t, d (a+2) t = true) (t : Nat) :
    side d a (t+1) = next (side d a t) (d (a+1) t) := by
  unfold side next
  dsimp
  rw [hd.2.2 (a+1), hd.2.2 (a+2), hd.2.2 (a+3), hd.2.2 (a+4),
      hd.2.2 (a+5), hd.2.2 (a+6), black t]
  simp

private theorem seven_hit {d : Nat → Column} {a b t : Nat}
    (room : a+7 ≤ b) (black : d (a+2) t = true)
    (h : seven (side d a t) (d (a+1) t) = true) : IsolatedAt d a b t 7 := by
  simp only [seven, side, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ((⟨l,r⟩|⟨⟨l,m⟩,r⟩)|⟨⟨l,m⟩,r⟩)|⟨⟨l,m⟩,r⟩
  · exact ⟨a+1,by omega,by omega,by omega,l,black,r⟩
  · exact ⟨a+3,by omega,by omega,by omega,l,m,r⟩
  · exact ⟨a+4,by omega,by omega,by omega,l,m,r⟩
  · exact ⟨a+5,by omega,by omega,by omega,l,m,r⟩

private theorem eight_hit {d : Nat → Column} {a b t : Nat}
    (room : a+8 ≤ b) (black : d (a+2) t = true)
    (h : eight (side d a t) (d (a+1) t) = true) : IsolatedAt d a b t 8 := by
  simp only [eight, side, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h|⟨⟨l,m⟩,r⟩
  · obtain ⟨j,hj,hb,hw,z⟩ := seven_hit (by omega : a+7 ≤ b) black h
    exact ⟨j,hj,hb,by omega,z⟩
  · exact ⟨a+6,by omega,by omega,by omega,l,m,r⟩

private theorem top {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e : Nat} (loss : FirstLoss d a e) (black : ∀ t, d (a+2) t = true) (s : Nat) :
    rank (side d a s) (side d a (s+2^e)) = 8 := by
  let f (t : Nat) := rank (side d a t) (side d a (t+2^e))
  have step (t : Nat) : f t ≤ f (t+1) ∧
      (f t = f (t+1) → f t = 8 ∨ (side d a t).c ≠ d (a+1) t) := by
    have h := checked (side d a t) (side d a (t+2^e)) (d (a+1) t)
    unfold f
    rw [show t+1+2^e=t+2^e+1 by omega,update hd black t,update hd black (t+2^e),loss.flip]
    exact ⟨h.1,h.2.1⟩
  have mono (t k : Nat) : f t ≤ f (t+k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (step (t+k)).1
  obtain ⟨p,hp,H⟩ := clocks (a+8)
  have cyc (t : Nat) : side d a (t+p) = side d a t := by
    unfold side
    rw [H (a+3) (by omega) t (by omega), H (a+4) (by omega) t (by omega),
      H (a+5) (by omega) t (by omega), H (a+6) (by omega) t (by omega),
      H (a+7) (by omega) t (by omega), H (a+8) (by omega) t (by omega)]
  have flat (t : Nat) : f t = f (t+1) := by
    have h := mono (t+1) (p-1)
    rw [show t+1+(p-1)=t+p by omega] at h
    have loop : f (t+p) = f t := by
      unfold f
      rw [show t+p+2^e=t+2^e+p by omega,cyc,cyc]
    exact Nat.le_antisymm (step t).1 (loop ▸ h : f (t+1) ≤ f t)
  change f s = 8
  apply Classical.byContradiction
  intro bad
  have same (k : Nat) : f (s+k) = f s := by
    induction k with
    | zero => rfl
    | succ k ih => exact (flat (s+k)).symm.trans ih
  have frozen (k : Nat) : d (a+1) (s+k) = d (a+1) s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := ((step (s+k+1)).2 (flat _)).resolve_left (fun eq => bad ((same (k+1)).symm.trans eq))
      rw [update hd black,ih] at h
      change (!d (a+1) s) ≠ d (a+1) (s+k+1) at h
      exact (show ∀ u v : Bool, (!u) ≠ v → v = u by decide) _ _ h
  have h := frozen (2^e)
  rw [loss.flip] at h
  cases v : d (a+1) s <;> simp [v] at h

/-- At least one half of the doubled clock shows a singleton within w steps. -/
def PairHit (d : Nat → Column) (a b e w s : Nat) :=
  IsolatedAt d a b s w ∨ IsolatedAt d a b (s+2^e) w

private theorem small {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a b : Nat} (loss : FirstLoss d a 0) (hab : NextWhite d a b) (s w : Nat)
    (hw : 3 ≤ w) : PairHit d a b 0 w s := by
  obtain ⟨black,delay,room,_⟩ := firstLoss_cascade_and_immediate_catch hd clocks loss hab
  have h3 : d (a+3) s = d (a+1) s := by
    -- The delayed equality also holds at tick zero by recurrence of the third wheel.
    obtain ⟨p,hp,H⟩ := clocks (a+3)
    rw [← H (a+3) (by omega) s (by omega), ← H (a+1) (by omega) s (by omega)]
    have v := loss.flip (s+p-1)
    rw [show 2^0=1 by rfl] at v
    rw [← show s+p-1+1=s+p by omega,delay,v]
  cases v : d (a+1) s with
  | false => exact Or.inl ⟨a+1,by omega,by omega,by omega,v,black _,h3.trans v⟩
  | true =>
    right
    refine ⟨a+1,by omega,by omega,by omega,?_,black _,?_⟩
    · rw [loss.flip,v]; rfl
    · change d (a+3) (s+1) = false
      rw [delay,v]; rfl

/-- Two consecutive phase pairs cannot both miss seven wheels.
Pairs two ticks apart cannot both miss eight wheels. -/
theorem paired_spacing {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    (PairHit d a b e 7 s ∨ PairHit d a b e 7 (s+1)) ∧
    (PairHit d a b e 8 s ∨ PairHit d a b e 8 (s+2)) := by
  by_cases he : e = 0
  · subst e
    exact ⟨Or.inl (small hd clocks loss hab s 7 (by decide)),
      Or.inl (small hd clocks loss hab s 8 (by decide))⟩
  have room := firstLoss_gap_ge_21_of_pos hd clocks (by omega) loss hab
  have black := (firstLoss_cascade_and_immediate_catch hd clocks loss hab).1
  have h := (checked (side d a s) (side d a (s+2^e)) (d (a+1) s)).2.2
    (top hd clocks loss black s)
  have yes7 (t : Nat) (h : (seven (side d a t) (d (a+1) t) ||
        seven (side d a (t+2^e)) (!d (a+1) t)) = true) : PairHit d a b e 7 t := by
    rw [← loss.flip,Bool.or_eq_true] at h
    exact h.imp (seven_hit (by omega) (black _)) (seven_hit (by omega) (black _))
  have yes8 (t : Nat) (h : (eight (side d a t) (d (a+1) t) ||
        eight (side d a (t+2^e)) (!d (a+1) t)) = true) : PairHit d a b e 8 t := by
    rw [← loss.flip,Bool.or_eq_true] at h
    exact h.imp (eight_hit (by omega) (black _)) (eight_hit (by omega) (black _))
  constructor
  · by_cases h0 : (seven (side d a s) (d (a+1) s) ||
        seven (side d a (s+2^e)) (!d (a+1) s)) = true
    · exact Or.inl (yes7 _ h0)
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h0
    right
    apply yes7
    rw [show s+1+2^e=s+2^e+1 by omega,update hd black s,update hd black (s+2^e),loss.flip]
    exact h.1 h0.1 h0.2 _
  · by_cases h0 : (eight (side d a s) (d (a+1) s) ||
        eight (side d a (s+2^e)) (!d (a+1) s)) = true
    · exact Or.inl (yes8 _ h0)
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h0
    right
    apply yes8
    rw [show s+2+2^e=s+2^e+1+1 by omega,update hd black (s+1),update hd black s,
        update hd black (s+2^e+1),update hd black (s+2^e),
        show s+2^e+1=s+1+2^e by omega,loss.flip,loss.flip]
    exact h.2 h0.1 h0.2 _ _

private theorem widen {d a b e s} (h : PairHit d a b e 7 s) : PairHit d a b e 8 s := by
  have up (t : Nat) (p : IsolatedAt d a b t 7) : IsolatedAt d a b t 8 := by
    obtain ⟨j,hj,hb,hw,z⟩ := p
    exact ⟨j,hj,hb,by omega,z⟩
  exact h.imp (up _) (up _)

/-- At least two different pairs in every three see a singleton by a+8.
The same tick of a pair need not work twice. -/
theorem two_of_three {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b) (s : Nat) :
    ∃ i j, i < j ∧ j < 3 ∧ PairHit d a b e 8 (s+i) ∧ PairHit d a b e 8 (s+j) := by
  obtain ⟨h,k⟩ := paired_spacing hd clocks loss hab s
  by_cases first : PairHit d a b e 8 s
  · rcases (paired_spacing hd clocks loss hab (s+1)).1 with h1|h2
    · exact ⟨0,1,by decide,by decide,first,widen h1⟩
    · exact ⟨0,2,by decide,by decide,first,widen h2⟩
  · exact ⟨1,2,by decide,by decide,widen (h.resolve_left (fun m => first (widen m))),
      k.resolve_left first⟩

/-- A missed phase pair across both intervals forces a singleton in the
first interval at one member of each of the two following pairs. -/
theorem after_double_miss {d : Nat → Column} (hd : Recurrence d) (clocks : PrefixClocks d)
    {a e b c s : Nat} (loss : FirstLoss d a e) (hab : NextWhite d a b)
    (bc : b ≤ c) (here : ¬ Catch d a c s) (opposite : ¬ Catch d a c (s+2^e)) :
    PairHit d a b e 7 (s+1) ∧ PairHit d a b e 8 (s+2) := by
  have bad (w : Nat) : ¬ PairHit d a b e w s := by
    rintro (h|h)
    · exact here (Rule30FirstLossBounds.catch_mono_right h.catch bc)
    · exact opposite (Rule30FirstLossBounds.catch_mono_right h.catch bc)
  obtain ⟨u,v⟩ := paired_spacing hd clocks loss hab s
  exact ⟨u.resolve_left (bad 7),v.resolve_left (bad 8)⟩

end Ruliology.CellularAutomata.Rule30PairedSpacing

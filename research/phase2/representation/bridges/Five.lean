import Reader

/-! Enlarge the allowable absolute error by a factor two. The first
coordinate remains independent, the second may consult the previous first. -/
namespace PhaseTwo.Five
open PhaseTwo.Signed PhaseTwo.Reader PhaseTwo.Reader.Cmd
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

def mid (q : Int) : Cmd :=
  if q = 15 then toggle else if q = 31 then keep else forceBit (decide (16 ≤ q))

def east (q : Int) (old : Bool) : Cmd :=
  if q%16 = 7 then (if old then toggle else forceBit true)
  else if q%16 = 15 then (if old then forceBit false else keep)
  else forceBit (decide (q%16 < 8))

def near (q : Nat → Int) (x : Nat → Bool) (t : Nat) := east (q t) (x (t-1))
def FiveFits (q : Nat → Int) : Prop :=
  ∀ t, 5 ≤ t → q t = value t / 2 ∨ q t = (value t / 2 + 31)%32

def orient (odd : Bool) (r : Int) := if odd then (14-r)%32 else r%32

private theorem norm_arith (s x a b c d e : Bool) (z : Int) :
    let v := 32*((1-2*bit (!s))*bit x+2*z)+Guard.code s e d c b a
    ∀ r : Int, 2*r ≤ v → v ≤ 2*r+3 →
    orient (!s) r = pack x a b c d e / 2 ∨ orient (!s) r = (pack x a b c d e / 2+31)%32 := by
  have B := fun y => show 0 ≤ bit y ∧ bit y ≤ 1 ∧ bit (!y) = 1-bit y by
    cases y <;> decide
  have := B x
  have := B a
  have := B b
  have := B c
  have := B d
  have := B e
  dsimp only
  intro r hl hu
  have rng : 0 ≤ pack x a b c d e ∧ pack x a b c d e < 64 := by unfold pack; omega
  have reflected (i t : Int) (h : 0 ≤ i) (h' : i < 64)
      (l : 2*t ≤ i) (u : i ≤ 2*t+3) :
      t%32 = i/2 ∨ t%32 = (i/2+31)%32 := by
    have b : t = i/2 ∨ t = i/2-1 := by omega
    rcases b with b|b
    · left; rw [b]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · right; rw [b,show i/2+31 = i/2-1+32*1 by omega,Int.add_mul_emod_self_left]
  cases s <;> simp [orient, Guard.code, show bit true = 1 by rfl, show bit false = 0 by rfl] at hl hu ⊢
  · have e : (14-r)%32 = (14-r+32*z)%32 := (Int.add_mul_emod_self_left _ _ _).symm
    rw [e]
    apply reflected _ _ rng.1 rng.2 <;> unfold pack <;> omega
  · have e : r%32 = (r+32*(-z))%32 := (Int.add_mul_emod_self_left _ _ _).symm
    rw [e]
    apply reflected _ _ rng.1 rng.2 <;> unfold pack <;> omega

/-- Applies to an arbitrary lower estimate of the shifted row, including
the independently rounded bands. No assumption on how that estimate was made. -/
theorem fits_lower (lo : Nat → Int)
    (bound : ∀ m : Nat, let v := 3^(m+5)-2*corrections 0 (m+5)-Guard.minimum (m+5)
                       lo (m+5) ≤ v ∧ v < lo (m+5)+2^(m+1)) :
    FiveFits (fun t => orient (Guard.neg t) (lo t / 2^(t-4))) := by
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m+5 := ⟨t-5,by omega⟩
  let a := row (m+5)
  obtain ⟨z, hz⟩ := prefix_whole (m+5) (m+5+1)
  have hx := Guard.top5 a m
  change PhaseTwo.Signed.read a (m+5) - Guard.minimum (m+5) = _ at hx
  rw [PhaseTwo.Signed.read, Guard.signed_power] at hz
  have hm : (2:Int)^(m+5) = 2^m*32 := by rw [Int.pow_add]; rfl
  rw [hm] at hz
  let k := (1-2*bit (Guard.neg (m+5))) * bit (a (m+5)) + 2*z
  let v := 32*k + Guard.code (Guard.neg m) (a m) (a (m+1)) (a (m+2)) (a (m+3)) (a (m+4))
  have id : X (m+5) - Guard.minimum (m+5) = 2^m*v + Guard.residue a m := by
    unfold v k a
    grind
  have h := bound m
  have j := jump 0 (m+5)
  rw [Nat.zero_add, show X 0 = 1 by rfl, Int.mul_one] at j
  obtain ⟨u,w⟩ := Guard.in_range a m
  let r := lo (m+5) / 2^(m+1)
  have hp : (0:Int) < 2^m := by omega
  have h2 : (0:Int) < 2^(m+1) := by rw [Int.pow_succ]; omega
  have l : r * 2^(m+1) ≤ lo (m+5) := (Int.le_ediv_iff_mul_le h2).mp (Int.le_refl _)
  have u' : lo (m+5) < (r+1) * 2^(m+1) := (Int.ediv_lt_iff_lt_mul h2).mp (by unfold r; omega)
  dsimp only at h
  rw [Int.pow_succ 2 m] at l u' h
  have hl : 2*r ≤ v := by
    have b : (2*r : Int) * 2^m < (v+1) * 2^m := by
      rw [show 2*r*2^m = r*(2^m*2) by grind, Int.add_mul, Int.one_mul,Int.mul_comm v]
      omega
    exact Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_right b (by omega))
  have hu : v ≤ 2*r+3 := by
    have b : v * 2^m < (2*r+3+1) * 2^m := by
      rw [show (2*r+3+1)*2^m = (r+1)*(2^m*2)+2^m*2 by grind, Int.mul_comm v]
      omega
    exact Int.le_of_lt_add_one (Int.lt_of_mul_lt_mul_right b (by omega))
  have ng : Guard.neg (m+5) = !Guard.neg m := by simp [Guard.neg]
  have val : value (m+5) = pack (a (m+5)) (a (m+4)) (a (m+3)) (a (m+2)) (a (m+1)) (a m) := by
    simp [value, a, row, Rule30Diagonals.R]
    congr 2 <;> omega
  have nr := norm_arith (Guard.neg m) (a (m+5)) (a (m+4)) (a (m+3)) (a (m+2)) (a (m+1)) (a m) z
  dsimp only
  rw [show m+5-4=m+1 by omega,ng,val]
  unfold v k at hl hu
  rw [ng] at hl hu
  exact nr r hl hu

def Cert (x a b c before : Bool) (r : Cmd) : Prop :=
  x = run r before ∧ (¬hard r → a ≠ b) ∧
    (r = toggle → rule x a b = rule a b c) ∧ (r = keep → a = !x)
instance (x a b c before : Bool) (r : Cmd) : Decidable (Cert x a b c before r) := by
  unfold Cert
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem gate : ∀ w x a b c d e f : Bool,
    let y := rule w x a
    let u := rule x a b
    let v := rule a b c
    let i := rule b c d
    let j := rule c d e
    let l := rule d e f
    let r := pack y u v i j l / 2
    Cert y u v i x (mid r) ∧ Cert u v i j a (east r x) ∧
    Cert y u v i x (mid ((r+31)%32)) ∧ Cert u v i j a (east ((r+31)%32) x) := by
  decide +kernel

theorem local_read {q : Nat → Int} (ok : FiveFits q) (t : Nat) (ht : 4 ≤ t) :
    Cert (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2) (cell (t+1) 3) (cell t 0) (mid (q (t+1))) ∧
    Cert (cell (t+1) 1) (cell (t+1) 2) (cell (t+1) 3) (cell (t+1) 4) (cell t 1) (east (q (t+1)) (cell t 0)) := by
  have h := gate (cell t (-1)) (cell t 0) (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6)
  rcases ok (t+1) (by omega) with l|l
  · rw [l]; exact ⟨h.1,h.2.1⟩
  · rw [l]; exact h.2.2

theorem tracks {q : Nat → Int} (ok : FiveFits q) :
    Follows (mid ∘ q) center ∧ Follows (near q center) (fun t => cell t 1) := by
  constructor
  · constructor
    · rintro (_|t) ht
      · omega
      · exact (local_read ok t (by omega)).1.1
    · rintro (_|t) ht r
      · omega
      · apply Classical.byContradiction
        intro hn
        exact (local_read ok (t+1) (by omega)).1.2.1 hn
          ((local_read ok t (by omega)).1.2.2.1 r)
  · constructor
    · rintro (_|t) ht
      · omega
      · exact (local_read ok t (by omega)).2.1
    · rintro (_|t) ht r
      · omega
      · apply Classical.byContradiction
        intro hn
        exact (local_read ok (t+1) (by omega)).2.2.1 hn
          ((local_read ok t (by omega)).2.2.2.1 r)


#print axioms fits_lower
#print axioms tracks

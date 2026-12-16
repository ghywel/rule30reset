import Decode

/-! The threshold is the minimum value on *three fewer* negabinary places. -/
namespace OnePhase
open Ruliology.CellularAutomata Rule30Jen SecondReading
open Rule30AlternatingArrivals

def bottom : Nat → Int
  | 0 => 0
  | n+1 => bottom n + min 0 ((-2 : Int)^n)

theorem residual (t : Nat) : ∀ n, 0 ≤ SecondReading.read t n - bottom n ∧ SecondReading.read t n - bottom n < 2 ^ n
  | 0 => by simp [bottom,SecondReading.read]
  | n+1 => by
    have := residual t n
    have := two_pow_pos n
    rw [SecondReading.read,bottom,Int.pow_succ (2 : Int)]
    rcases neg_two_pow n with ⟨p,_⟩ | ⟨p,_⟩ <;> rw [p] <;>
      rcases bit_cases (cell t ((t : Int) - n)) with ⟨_,b⟩ | ⟨_,b⟩ <;> rw [b] <;> omega

theorem inside {n : Nat} (h : 2 ≤ n) : bottom (n+3) < bottom n ∧ bottom n < 0 := by
  have neg : ∀ m, 2 ≤ m → bottom m < 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases b : 2 ≤ m
      · specialize ih b; rw [bottom]; omega
      · rw [show m+1 = 2 by omega]; decide
  refine ⟨?_,neg _ h⟩
  rw [bottom,bottom,bottom, Int.pow_succ (-2 : Int) (n+1), Int.pow_succ (-2 : Int) n]
  have := two_pow_pos n
  rcases neg_two_pow n with ⟨p,_⟩ | ⟨p,_⟩ <;> rw [p] <;> omega

def offsetDigit (t : Nat) := decide ((X t - bottom (t-3)) / 2^t % 2 = 1)

theorem read3 {n : Nat} (h : cell (n+3) 0 = false) :
    offsetDigit (n+3) =
      if (n+3)%2 = 1 then (!cell (n+3) 1 && cell (n+3) 2)
      else !(!cell (n+3) 1 && (cell (n+3) 2 || !cell (n+3) 3)) := by
  let t := n+3
  obtain ⟨v,hv⟩ := read_split t t t
  rw [show t+1+t=2*t+1 by omega, Int.sub_self, show cell t 0 = false from h,
    show bit false = 0 from rfl, Int.mul_zero, Int.add_zero, Int.pow_succ (2 : Int) t,
    show (2:Int)^t*2*v = (1*0+2*v)*2^t by grind] at hv
  have s : -((2:Int)^t) < SecondReading.read t t - bottom n ∧ SecondReading.read t t - bottom n < 2^t := by
    have g := residual t n
    have a := two_pow_pos n
    change -((2:Int)^(n+3)) < SecondReading.read t (n+3) - bottom n ∧ SecondReading.read t (n+3) - bottom n < 2^(n+3)
    rw [SecondReading.read,SecondReading.read,SecondReading.read, Int.pow_succ (-2 : Int) (n+1), Int.pow_succ (-2 : Int) n,
      Int.pow_succ (2 : Int) (n+2),Int.pow_succ (2 : Int) (n+1),Int.pow_succ (2 : Int) n]
    rcases neg_two_pow n with ⟨p,_⟩ | ⟨p,_⟩ <;> rw [p] <;>
      simp only [bit] <;> split <;> split <;> split <;> omega
  have q := floor_bit (s:=1) (δ:=0) (W:=v) (two_pow_pos t) s.1 s.2 (by decide) (by decide)
  have r : X t - bottom n = SecondReading.read t t - bottom n + (1*0+2*v)*2^t := by unfold X; rw [hv]; omega
  unfold offsetDigit
  rw [show n+3-3 = n by omega,r,q]
  have g := residual t n
  have a := two_pow_pos n
  change decide ((if SecondReading.read t (n+3) - bottom n < 0 then 1-(0:Int) else 0) = 1) = _
  rw [SecondReading.read,SecondReading.read,SecondReading.read, Int.pow_succ (-2 : Int) (n+1), Int.pow_succ (-2 : Int) n,
    show (t:Int)-n=3 by unfold t; omega, show (t:Int)-((n+1:Nat):Int)=2 by unfold t; omega,
    show (t:Int)-((n+2:Nat):Int)=1 by unfold t; omega]
  unfold t at *
  rcases neg_two_pow n with ⟨p,hp⟩ | ⟨p,hp⟩ <;> rw [p] <;>
    cases cell (n+3) 1 <;> cases cell (n+3) 2 <;> cases cell (n+3) 3 <;>
    (first | rw [ite_eq_left (show (n+3)%2 = 1 by omega)] | rw [ite_eq_right (show ¬ (n+3)%2 = 1 by omega)]) <;>
      simp [bit] <;> omega

theorem offset_eq {T k : Nat} (h : AltCenter T) (hk : 35 ≤ k) :
    offsetDigit (W T k) =
      if T%2 = 0 then decide (row T k%4=2)
      else !(!((row T k).testBit 0) && ((row T k).testBit 1 || !((row T k).testBit 2))) := by
  have u := read3 (n:=W T k-3) (by
    rw [Nat.sub_add_cancel (show 3 ≤ W T k by unfold W; omega)]
    exact (h k).2)
  rw [Nat.sub_add_cancel (show 3 ≤ W T k by unfold W; omega)] at u
  have a (j : Nat) (hj : j < 7) : (row T k).testBit j = cell (W T k) (↑j + 1) := by
    unfold row
    rw [code_bit]
    simp [hj,Rule30Ether.trueRight]
  have d : (!((row T k).testBit 0) && (row T k).testBit 1) = decide (row T k%4=2) :=
    (by decide +kernel : ∀ x : Fin 128, (!x.val.testBit 0 && x.val.testBit 1) =
      decide (x.val%4=2)) ⟨row T k,code_lt ..⟩
  rw [u,← d, a 0 (by decide),a 1 (by decide),a 2 (by decide)]
  by_cases b : T%2=0
  · rw [ite_eq_left (show W T k%2=1 by unfold W; omega),ite_eq_left b]; rfl
  · rw [ite_eq_right (show ¬W T k%2=1 by unfold W; omega),ite_eq_right b]; rfl

theorem offset_aperiodic {T : Nat} (h : AltCenter T) :
    ¬ EventuallyPeriodic (fun k => offsetDigit (W T k)) := by
  rintro ⟨n,p,hp,q⟩
  by_cases a : T%2=0
  · apply (leading_tests h).1
    refine ⟨n+35,p,hp,fun k hk => ?_⟩
    specialize q k (by omega)
    dsimp only at q ⊢
    rwa [offset_eq (k:=k+p) h (by omega),offset_eq (k:=k) h (by omega),ite_eq_left a,ite_eq_left a] at q
  · apply (leading_tests h).2.2
    refine ⟨n+35,p,hp,fun k hk => ?_⟩
    specialize q k (by omega)
    dsimp only at q ⊢
    rw [offset_eq (k:=k+p) h (by omega),offset_eq (k:=k) h (by omega),ite_eq_right a,ite_eq_right a] at q
    simpa only [Bool.not_not] using congrArg Bool.not q

end OnePhase

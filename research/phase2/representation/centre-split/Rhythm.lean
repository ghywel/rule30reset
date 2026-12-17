import Code

/-!
# The same western code returns when the alternating part grows

For h positive the code on h letters repeats after 2^h additional
alternating digits. This is an upper period, not a least period.
-/
namespace SplitForecast.Stripe

private def Return (h p : Nat) : Prop :=
  ∀ {x : Film} {K : Nat}, Rule x → 2 ≤ K → Prefix x (K+p) →
    ∀ j : Nat, j < K+h → x p (-1-(j:Int)) = x 0 (-1-↑(p+j))

private theorem once : Return 1 2 := by
  intro x K hx hk a j hj
  by_cases v : j < K
  · rw [stripe_at hx a 2 j (by omega),a _ (by omega)]
    unfold stripe
    grind
  rw [show j=K by omega]
  have along (t : Nat) (ht : t < 2) :
      x (t+1) (-1-↑(K+1-t)) = !x t (-1-↑(K+2-t)) := by
    rw [hx, show -1-↑(K+1-t)-(1:Int) = -1-↑(K+2-t) by omega,
        show -1-↑(K+1-t)+(1:Int) = -1-↑(K-t) by omega,
        stripe_at hx a t (K+1-t) (by omega),stripe_at hx a t (K-t) (by omega)]
    have u : (stripe (K+1-t) || stripe (K-t)) = true := by unfold stripe; grind
    rw [u,Bool.xor_true]
  have s := along 1 (by decide)
  have v0 := along 0 (by decide)
  rw [show K+2-1=K+1-0 by omega,show (1:Nat)=0+1 by omega,v0] at s
  simpa [Nat.add_comm 2 K] using s

/-- A repeat of the inner digits gives the same flip on the next digit.
Two copies of that flip cancel. -/
private theorem twice {h p : Nat} (e : p%2 = 0) (r : Return h p) : Return (h+1) (p+p) := by
  intro x K hx hk a j hj
  rw [← Nat.add_assoc] at a
  let u : Film := fun t i => x t (i-p)
  let v : Film := fun t i => x (p+t) i
  have hu : Rule u := by
    intro t i
    unfold u
    rw [hx,show i-p-1=i-1-p by omega, show i-p+1=i+1-p by omega]
  have hv : Rule v := fun t i => hx (p+t) i
  have b : Prefix u p := by
    intro i hi
    unfold u
    rw [show -1-(i:Int)-↑p = -1-↑(p+i) by omega,a _ (by omega)]
    unfold stripe
    grind
  have c : Prefix v p := by
    intro i hi
    exact stripe_at hx a p i (by omega)
  have f := r hx (K:=K+p) (by omega) a
  have g : ∀ i : Nat, i < p+j → u 0 (-1-(i:Int)) = v 0 (-1-(i:Int)) := by
    intro i hi
    unfold u v
    rw [show -1-(i:Int)-↑p = -1-↑(p+i) by omega, Nat.add_zero, f i (by omega)]
  have iff : u p (-1-(j:Int)) = v p (-1-(j:Int)) ↔
      u 0 (-1-↑(p+j)) = v 0 (-1-↑(p+j)) := by
    constructor
    · exact fun w => Classical.byContradiction fun n => west_diff hu hv b c g n w
    · intro same
      have t : ∀ i : Nat, i < p+(j+1) → u 0 (-1-(i:Int)) = v 0 (-1-(i:Int)) := by
        intro i hi
        by_cases z : i < p+j
        · exact g i z
        rwa [show i=p+j by omega]
      exact west_same hu hv b c t j (by omega)
  unfold u v at iff
  rw [show -1-(j:Int)-↑p = -1-↑(p+j) by omega,
      show -1-↑(p+j)-(p:Int) = -1-↑(p+p+j) by omega,Nat.add_zero] at iff
  exact (by decide : ∀ a b c : Bool, (a=b ↔ c=a) → b=c) _ _ _ iff

private theorem returns (h : Nat) : Return (h+1) (2^(h+1)) := by
  induction h with
  | zero => exact once
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact twice (by rw [Nat.pow_succ]; omega) ih

/-- The output code at length K repeats at length K+2^h for h letters.
No relation between the two right halves, pins or farther west is needed. -/
theorem code_repeats {x y : Film} {K m h : Nat} (hx : Rule x) (hy : Rule y)
    (a : Prefix x K) (b : Prefix y (K+2^h)) (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (same : ∀ j : Nat, j < h → x 0 (-1-↑(K+j)) = y 0 (-1-↑(K+2^h+j))) :
    ∀ j : Nat, j < h → x (K+j+1) 0 = y (K+2^h+j+1) 0 := by
  cases h with
  | zero => simp
  | succ n =>
    let p := 2^(n+1)
    let z : Film := fun t i => y (p+t) i
    have hz : Rule z := fun t i => hy (p+t) i
    have c : Prefix z K := fun i hi => stripe_at hy b p i (by omega)
    have r : Return (n+1) p := returns n
    have near : ∀ i : Nat, i < K+(n+1) → x 0 (-1-(i:Int)) = z 0 (-1-(i:Int)) := by
      intro i hi
      by_cases l : i < K
      · exact (a i l).trans (c i l).symm
      have s := same (i-K) (by omega)
      rw [show K+(i-K)=i by omega, show K+2^(n+1)+(i-K)=p+i by unfold p; omega] at s
      exact s.trans (r hy (K:=K) (by omega) b i hi).symm
    intro j hj
    have eq := inside hx hz a c wide near (j+1) 0 (by omega) (by omega) (by omega)
    unfold z at eq
    rwa [← Nat.add_assoc,show p+(K+j+1)=K+2^(n+1)+j+1 by unfold p; omega] at eq

/-- A representative row for each of the eight extensions. -/
private def sample (a b c : Bool) : Film :=
  grow fun i => if -9 ≤ i ∧ i < 0 then stripe (-i-1).toNat else
    if i = -10 then a else if i = -11 then b else if i = -12 then c else false

private theorem eight_codes : ∀ a b c : Bool,
    sample a b c 10 0 = a ∧ sample a b c 11 0 = (a == b) ∧ sample a b c 12 0 = (a ^^ c) := by
  decide +kernel

/-- At K=9 the three-letter permutation is affine over the two-element field. -/
theorem three_bits {x : Film} (hx : Rule x) (p : Prefix x 9) :
    x 10 0 = x 0 (-10) ∧ x 11 0 = (x 0 (-10) == x 0 (-11)) ∧
      x 12 0 = (x 0 (-10) ^^ x 0 (-12)) := by
  let y := sample (x 0 (-10)) (x 0 (-11)) (x 0 (-12))
  have hy : Rule y := fun _ _ => rfl
  have q : Prefix y 9 := by
    intro j hj
    simp only [y,sample,grow,ite_eq_left (show -9 ≤ -1-(j:Int) ∧ -1-(j:Int) < 0 by omega),
      show (-(-1-(j:Int))-1).toNat = j by omega]
  have w : ∀ j : Nat, j < 9+3 → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
    intro j hj
    by_cases l : j < 9
    · exact (p _ l).trans (q _ l).symm
    obtain rfl | rfl | rfl : j=9 ∨ j=10 ∨ j=11 := by omega
    all_goals rfl
  have f (n : Nat) (hn : n ≤ 3) : x (9+n) 0 = y (9+n) 0 :=
    inside (m:=1) hx hy p q (by decide) w n 0 (by omega) (by omega) (by omega)
  have r := eight_codes (x 0 (-10)) (x 0 (-11)) (x 0 (-12))
  exact ⟨(f 1 (by decide)).trans r.1,(f 2 (by decide)).trans r.2.1,
    (f 3 (by decide)).trans r.2.2⟩

end SplitForecast.Stripe

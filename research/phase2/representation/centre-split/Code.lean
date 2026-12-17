import ShieldWord
import Visibility

/-!
# The centre word after an alternating west

Read K alternating cells from −1 outwards, black first. Forget the initial
centre and the entire east. When K ≥ 7m+2, the next 4m−1 western cells
select the centre word of that length after tick K by a prefix-preserving
bijection. The proof uses the moving end of the black shield.
-/
namespace SplitForecast.Stripe

variable {x y : Film} {K h m : Nat}

private theorem moving (hx : Rule x) (a : Prefix x K) :
    ∀ q t : Nat, 9*q ≤ t → t < K+2*q → x t (-1+2*(q:Int)) = true := by
  intro q
  induction q with
  | zero => exact fun t _ ht => pinned hx a t ht
  | succ q ih =>
    intro t ht hu
    have s := (shield hx (-1+2*(q:Int)) (t-9)
      (fun u l r => ih u (by omega) (by omega))).2
    rwa [show t-9+9=t by omega, show -1+2*(q:Int)+2 = -1+2*(↑(q+1):Int) by omega] at s

/-- Both the diagonal bit and its OR with the bit ahead are known. -/
theorem diagonal (hx : Rule x) (a : Prefix x K) (wide : 7*m+2 ≤ K)
    (n : Nat) (hn : n < 2*m) :
    x (K+n) n = decide (n%2 = 1) ∧ (x (K+n) n || x (K+n) (n+1)) = true := by
  by_cases p : n%2 = 1
  · have s := moving hx a (n/2+1) (K+n) (by omega) (by omega)
    rw [show -1+2*(↑(n/2+1):Int) = n by omega] at s
    simp [p,s]
  · have s := shield hx (-1+2*(↑(n/2):Int)) (K+n-9)
      (fun u l r => moving hx a (n/2) u (by omega) (by omega))
    rw [show K+n-9+9=K+n by omega,show -1+2*(↑(n/2):Int)+1=n by omega,
        show -1+2*(↑(n/2):Int)+2=n+1 by omega,
        moving hx a (n/2) _ (by omega) (by omega)] at s
    simp [p,s.1,s.2]

/-- On the moving edge the open OR erases the still unknown input on its right. -/
private theorem inside (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K)
    (p : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ n : Nat, ∀ i : Int, -(h:Int)+n ≤ i → i ≤ n → i+n < 4*(m:Int) →
        x (K+n) i = y (K+n) i := by
  intro n
  induction n with
  | zero =>
    intro i lo hi cap
    by_cases v : i = 0
    · subst i
      exact (diagonal hx a wide 0 (by omega)).1.trans (diagonal hy b wide 0 (by omega)).1.symm
    have u := west_same hx hy a b p (-i-1).toNat (by omega)
    rwa [show -1-(↑(-i-1).toNat:Int)=i by omega] at u
  | succ n ih =>
    intro i lo hi cap
    by_cases v : i = ↑(n+1)
    · subst i
      exact (diagonal hx a wide _ (by omega)).1.trans (diagonal hy b wide _ (by omega)).1.symm
    rw [← Nat.add_assoc,hx,hy,ih (i-1) (by omega) (by omega) (by omega)]
    by_cases u : i = n
    · subst i
      rw [(diagonal hx a wide n (by omega)).2,(diagonal hy b wide n (by omega)).2]
    rw [ih i (by omega) (by omega) (by omega), ih (i+1) (by omega) (by omega) (by omega)]

/-- Two extensions first differing at the next digit give opposite outputs
at precisely that step, even if the two eastern halves are unrelated. -/
theorem read_next (hx : Rule x) (hy : Rule y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K) (short : h+1 < 4*m)
    (p : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    (∀ n ≤ h, x (K+n) 0 = y (K+n) 0) ∧
    (x (K+h+1) 0 = y (K+h+1) 0 ↔ x 0 (-1-↑(K+h)) = y 0 (-1-↑(K+h))) := by
  have s := inside hx hy a b wide p
  refine ⟨fun n hn => s n 0 (by omega) (by omega) (by omega),?_⟩
  constructor
  · intro eq
    have move : ∀ n ≤ h, x (K+n) (-(h:Int)+n-1) = y (K+n) (-(h:Int)+n-1) →
        x K (-1-(h:Int)) = y K (-1-(h:Int)) := by
      intro n
      induction n with
      | zero => intro _; rw [show -(h:Int)+↑(0:Nat)-1 = -1-h by omega]; exact id
      | succ n ih =>
        intro hn e
        apply ih (by omega)
        rw [show -(h:Int)+↑(n+1)-1 = -(h:Int)+n by omega, ← Nat.add_assoc,hx,hy,
            s n (-(h:Int)+n) (by omega) (by omega) (by omega),
            s n (-(h:Int)+n+1) (by omega) (by omega) (by omega)] at e
        exact Bool.xor_left_inj.mp e
    have g : (x (K+h) 0 || x (K+h) 1) = (y (K+h) 0 || y (K+h) 1) := by
      by_cases v : h = 0
      · subst h
        exact (diagonal hx a wide 0 (by omega)).2.trans (diagonal hy b wide 0 (by omega)).2.symm
      rw [s h 0 (by omega) (by omega) (by omega),s h 1 (by omega) (by omega) (by omega)]
    rw [hx,hy,show (0:Int)+1=1 by decide,g] at eq
    have endpt := move h (by omega)
    rw [show -(h:Int)+h-1 = 0-1 by omega] at endpt
    exact Classical.byContradiction fun e => west_diff hx hy a b p e (endpt (Bool.xor_left_inj.mp eq))
  · intro e
    have u : ∀ j : Nat, j < K+(h+1) → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
      intro j hj
      by_cases v : j < K+h
      · exact p j v
      rwa [show j=K+h by omega]
    rw [Nat.add_assoc]
    exact inside hx hy a b wide u (h+1) 0 (by omega) (by omega) (by omega)


/-- Every fork in the indicated interval is visible, on either side. -/
theorem read_visible (hx : Rule x) (a : Prefix x K) (wide : 7*m+2 ≤ K)
    (short : h+1 < 4*m) : Visibility.Visible x (K+h) := by
  intro y hy p c
  have agree : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
    intro j hj
    rw [show -1-(j:Int) = -↑j-1 by omega]
    exact p _ hj
  have b : Prefix y K := fun j hj => (agree j (by omega)).symm.trans (a j hj)
  have z := (read_next hx hy a b wide short agree).2.mp (c _ (by omega))
  unfold Visibility.west
  rwa [show -(↑(K+h):Int)-1 = -1-↑(K+h) by omega]

private def grow (r : Int → Bool) : Film
  | 0 => r
  | t+1 => fun i => grow r t (i-1) ^^ (grow r t i || grow r t (i+1))

/-- All requested output words occur for arbitrary rows. Additional bits outside
the prescribed western window, including the initial centre, can be chosen freely. -/
theorem prescribe (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (r : Int → Bool) (goal : Nat → Bool) :
    ∃ x, Rule x ∧ Prefix x K ∧
      (∀ i : Int, i < -↑(K+h) ∨ 0 ≤ i → x 0 i = r i) ∧
      ∀ n < h, x (K+n+1) 0 = goal n := by
  induction h with
  | zero =>
    refine ⟨grow (fun i => if -↑K ≤ i ∧ i < 0 then stripe (-i-1).toNat else r i),
      fun _ _ => rfl,?_,?_,by simp⟩
    · intro j hj
      simp only [grow,ite_eq_left (show -↑K ≤ -1-(j:Int) ∧ -1-(j:Int) < 0 by omega),
        show (-(-1-(j:Int))-1).toNat = j by omega]
    · intro i hi
      simp only [grow,ite_eq_right (show ¬ (-↑K ≤ i ∧ i < 0) by omega)]
  | succ h ih =>
    obtain ⟨x,hx,a,out,u⟩ := ih (by omega)
    by_cases eq : x (K+h+1) 0 = goal h
    · refine ⟨x,hx,a,fun i hi => out i (by omega),?_⟩
      intro n hn
      by_cases e : n = h
      · exact e ▸ eq
      exact u n (by omega)
    let y := grow (fun i => if i = -1-↑(K+h) then !x 0 i else x 0 i)
    have hy : Rule y := fun _ _ => rfl
    have same (i : Int) (hi : i ≠ -1-↑(K+h)) : y 0 i = x 0 i := by simp only [y,grow,ite_eq_right hi]
    have b : Prefix y K := fun j hj => (same _ (by omega)).trans (a j hj)
    have test := read_next hx hy a b wide short (fun j hj => (same _ (by omega)).symm)
    refine ⟨y,hy,b,fun i hi => (same i (by omega)).trans (out i (by omega)),?_⟩
    intro n hn
    by_cases e : n = h
    · subst n
      have diff := mt test.2.mp (by simp [y,grow])
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → c = b) _ _ _ eq diff
    rw [Nat.add_assoc,← test.1 (n+1) (by omega),← Nat.add_assoc,u n (by omega)]

end SplitForecast.Stripe

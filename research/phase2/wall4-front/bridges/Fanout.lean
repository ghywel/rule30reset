import Pins

/-!
One unknown bit determines arbitrarily many sites of one future row.
Only a finite stripe is required. The two exterior tails are arbitrary.
-/
namespace PhaseTwo.Fanout
open PhaseTwo.Pins

def board (i : Int) : Bool := decide (i%2 = 0)

/-- A stripe from 0 to B inclusive, starting and ending black. -/
def Stripe (x : Row) (B : Int) : Prop :=
  board B = true ∧ ∀ i, 0 ≤ i → i ≤ B → x i = board i

private theorem alternate (i : Int) : board (i+1) = !board i := by
  apply Bool.eq_iff_iff.mpr
  simp [board]
  omega

variable {x : Row} {B : Int}

private theorem black_or (s : Nat) (hs : ∀ i : Int, s ≤ i → i ≤ B → X x s i = board i)
    (endBlack : board B = true) (i : Int) (lo : s ≤ i) (hi : i ≤ B) :
    (X x s i || X x s (i+1)) = true := by
  rw [hs i lo hi]
  by_cases last : i = B
  · rw [last,endBlack]; rfl
  rw [hs (i+1) (by omega) (by omega),alternate]
  cases board i <;> rfl

/-- The terminal black masks the arbitrary eastern exterior. -/
theorem stripe_stays (stripe : Stripe x B) (s : Nat) (i : Int) (lo : s ≤ i) (hi : i ≤ B) :
    X x s i = board i := by
  induction s generalizing i with
  | zero => exact stripe.2 i (by omega) hi
  | succ s ih =>
    simp only [X]
    rw [black_or s ih stripe.1 i (by omega) hi,ih (i-1) (by omega) (by omega),Bool.xor_true,
        ← alternate,show i-1+1=i by omega]

/-- In the moving frame the first two traces alternate. The remaining
ones accumulate ORs of their two predecessors. -/
def lane (x : Row) : Nat → Nat → Bool
  | 0, j => x (-(j:Int))
  | s+1, 0 => !lane x s 0
  | s+1, 1 => !lane x s 1
  | s+1, j+2 => xor (lane x s (j+2)) (lane x s (j+1) || lane x s j)

private theorem top (x : Row) (h : x 0 = true) (s : Nat) : lane x s 0 = board s := by
  induction s with
  | zero => simpa [lane,board] using h
  | succ s ih => rw [lane,ih,Int.natCast_succ,alternate]

/-- At the final tick B+1 only lane zero may have lost contact with
the true row. All lanes j≥1 are still exact. -/
theorem physical (stripe : Stripe x B) (s j : Nat)
    (time : (s:Int) ≤ B+1) (safe : (s:Int) ≤ B ∨ 1 ≤ j) :
    cone x s (-(j:Int)) = lane x s j := by
  induction s generalizing j with
  | zero => simp [cone,X,lane]
  | succ s ih =>
    match j with
    | 0 =>
      have h0 : x 0 = true := stripe.2 0 (by omega) (by omega)
      simp only [cone,Int.natCast_zero,Int.neg_zero,Int.zero_add]
      rw [top x h0,stripe_stays stripe (s+1) _ (by omega) (by omega)]
    | 1 =>
      rw [step,lane,ih 1 (by omega) (Or.inr (by omega))]
      have active : (cone x s (-((1:Nat):Int)+1) || cone x s (-((1:Nat):Int)+2)) = true := by
        unfold cone
        rw [show -((1:Nat):Int)+1+s=s by omega,show -((1:Nat):Int)+2+s=s+1 by omega]
        exact black_or s (stripe_stays stripe s) stripe.1 _ (by omega) (by omega)
      rw [active,Bool.xor_true]
    | j+2 =>
      rw [step,lane,show -((j+2:Nat):Int)+1= -((j+1:Nat):Int) by omega,
          show -((j+2:Nat):Int)+2= -(j:Int) by omega]
      rw [ih (j+2) (by omega) (Or.inl (by omega)),
          ih (j+1) (by omega) (Or.inl (by omega)),
          ih j (by omega) (Or.inl (by omega))]

private theorem twice (f g : Nat → Bool) (P : Nat)
    (rule : ∀ s, f (s+1) = xor (f s) (g s)) (per : ∀ s, g (s+P) = g s) (s : Nat) :
    f (s+P+P) = f s := by
  have diff (t : Nat) : xor (f (t+P)) (f t) = xor (f P) (f 0) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show t+1+P=t+P+1 by omega,rule (t+P),rule t,per,← ih]
      cases f (t+P) <;> cases f t <;> cases g t <;> rfl
  have eq := (diff (s+P)).trans (diff s).symm
  revert eq
  cases f (s+P+P) <;> cases f (s+P) <;> cases f s <;> decide

/-- A period for all the traces through j=k. -/
theorem period (x : Row) (k : Nat) (pos : 1 ≤ k) (s j : Nat) (le : j ≤ k) :
    lane x (s+2^k) j = lane x s j := by
  cases k with
  | zero => omega
  | succ k =>
    induction k generalizing s j with
    | zero =>
      have : j=0 ∨ j=1 := by omega
      rcases this with e|e <;> subst j <;>
        rw [Nat.pow_one,lane,lane,Bool.not_not]
    | succ k ih =>
      rw [Nat.pow_succ,show s+2^(k+1)*2=s+2^(k+1)+2^(k+1) by omega]
      by_cases lt : j ≤ k+1
      · rw [ih _ j (by omega) lt,ih s j (by omega) lt]
      have e : j=k+2 := by omega
      subst j
      apply twice (fun t => lane x t (k+2))
        (fun t => lane x t (k+1) || lane x t k) _ (fun t => by rw [lane])
      intro t
      rw [ih t (k+1) (by omega) (by omega),ih t k (by omega) (by omega)]

/-- Work one tick backwards from the return. -/
theorem copies (x : Row) (k t : Nat) (pos : 1 ≤ k) (time : t+1=2^k)
    (start : x 0 = true) (white : ∀ j : Nat, 2 ≤ j → j ≤ k → x (-(j:Int)) = false)
    (j : Nat) (le : j ≤ k) :
    lane x t j = (decide (0 < j) && !x (-1)) := by
  have back (i : Nat) (hi : i ≤ k) : lane x (t+1) i = x (-(i:Int)) := by
    simpa [time,lane] using period x k pos 0 i hi
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have eq := back j le
    match j with
    | 0 =>
      rw [lane,Int.natCast_zero,Int.neg_zero,start] at eq
      simpa using eq
    | 1 =>
      rw [lane] at eq
      change (!lane x t 1) = x (-1) at eq
      rw [← eq]
      simp
    | j+2 =>
      rw [lane,white _ (by omega) le,
          ih (j+1) (by omega) (by omega),ih j (by omega) (by omega)] at eq
      revert eq
      cases lane x t (j+2) <;> cases x (-1) <;> cases decide (0<j) <;> simp

/-- For arbitrary k, all k eastern outputs are the complement of the
single western one. Both tails outside the prescribed block are free. -/
theorem fanout (k t : Nat) (pos : 1 ≤ k) (time : t+1 = 2^k)
    (white : ∀ i : Int, -2*t-1 ≤ i → i ≤ -2 → x i = false)
    (stripe : ∀ i : Int, 0 ≤ i → i < t → x i = board i) :
    X x t (-1-t) = x (-1) ∧
    ∀ j : Nat, 1 ≤ j → j ≤ k → X x t ((t:Int)-j) = !x (-1) := by
  have le : k < 2^k := Nat.lt_two_pow_self
  have edge : board ((t:Int)-1) = true := by
    unfold board
    apply decide_eq_true
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ] at time; omega
  have line : Stripe x ((t:Int)-1) := ⟨edge,fun i lo hi => stripe i lo (by omega)⟩
  constructor
  · have eq := white_gap (x:=x) (a:= -2*t-1) t (by omega)
      (fun i lo hi => white i (by omega) (by omega))
    rw [show -2*(t:Int)-1+t= -1-t by omega,show -2*(t:Int)-1+2*t= -1 by omega,
        white _ (by omega) (by omega),Bool.false_xor] at eq
    exact eq
  · intro j hj bound
    have eq := physical line t j (by omega) (Or.inr hj)
    have h0 : x 0 = true := stripe 0 (by omega) (by omega)
    have main := copies x k t pos time h0
      (fun i hi limit => white _ (by omega) (by omega)) j bound
    unfold cone at eq
    rw [show -(j:Int)+t=t-j by omega,main,decide_eq_true (show 0<j by omega),Bool.true_and] at eq
    exact eq

/-- Both assignments occur, including on finitely supported rows. -/
def exampleRow (t : Nat) (b : Bool) : Row := fun i =>
  if i= -1 then b else if 0 ≤ i ∧ i < t then board i else false

theorem attainable (k t : Nat) (pos : 1 ≤ k) (time : t+1 = 2^k) (b : Bool) :
    X (exampleRow t b) t (-1-t) = b ∧
    ∀ j : Nat, 1 ≤ j → j ≤ k → X (exampleRow t b) t ((t:Int)-j) = !b := by
  have white (i : Int) (_ : -2*t-1 ≤ i) (hi : i ≤ -2) : exampleRow t b i = false := by
    simp [exampleRow,show i ≠ -1 by omega,show ¬ 0 ≤ i by omega]
  have stripe (i : Int) (lo : 0 ≤ i) (hi : i < t) : exampleRow t b i = board i := by
    simp [exampleRow,show i ≠ -1 by omega,lo,hi]
  have eq := fanout k t pos time white stripe
  rwa [show exampleRow t b (-1) = b by simp [exampleRow]] at eq

/-- The 2t diameter is sharp for independently free holes. Splice any
two rows respecting the same pointwise pin constraints. At sites farther
than 2t apart one may choose their values independently. -/
theorem splice (pins : Int → Bool → Prop) (x y : Row)
    (hx : ∀ i, pins i (x i)) (hy : ∀ i, pins i (y i))
    (t : Nat) (l r : Int) (gap : l+2*t < r) :
    ∃ z : Row, (∀ i, pins i (z i)) ∧ X z t l = X x t l ∧ X z t r = X y t r := by
  let z : Row := fun i => if i ≤ l+t then x i else y i
  refine ⟨z,?_,?_,?_⟩
  · intro i
    unfold z
    split
    · exact hx i
    · exact hy i
  · have eq := same (a:=l-t) (x:=z) (y:=x) t
      (fun i _ hi => by simp [z,show i ≤ l+t by omega])
    unfold cone at eq
    rwa [show l-t+t=l by omega] at eq
  · have eq := same (a:=r-t) (x:=z) (y:=y) t
      (fun i lo _ => by simp [z,show ¬ i ≤ l+t by omega])
    unfold cone at eq
    rwa [show r-t+t=r by omega] at eq

/-! Two independent unknowns with product observations. -/

/-- Input prefix, counted westwards from site zero. -/
def initial (b u : Bool) : Nat → Bool
  | 0 => true
  | 1 => b
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => u
  | _+6 => false

private def oneBefore (b u : Bool) : Nat → Bool
  | 0 => false
  | 1 => !b
  | 2 => !b
  | 3 => b
  | 4 => false
  | _+5 => xor b u

/-- Two ticks before the return. After the four positive depths
b,b,0,b the triple u,bu,b repeats as far as the known prefix goes. -/
def twoBefore (b u : Bool) : Nat → Bool
  | 0 => true
  | 1 => b
  | 2 => b
  | 3 => false
  | 4 => b
  | i+5 => if i%3=0 then u else if i%3=1 then b && u else b

private def forward (v : Nat → Bool) : Nat → Bool
  | 0 => !v 0
  | 1 => !v 1
  | j+2 => xor (v (j+2)) (v (j+1) || v j)

private theorem last_step (b u : Bool) (j : Nat) :
    forward (oneBefore b u) j = initial b u j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => cases b <;> cases u <;> rfl

private theorem previous_step (b u : Bool) (j : Nat) :
    forward (twoBefore b u) j = oneBefore b u j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases b <;> cases u <;> rfl
  | i+7 =>
    change xor (twoBefore b u (i+2+5)) (twoBefore b u (i+1+5) || twoBefore b u (i+5)) =
      xor b u
    rw [twoBefore,twoBefore,twoBefore]
    have : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
    rcases this with e | e | e
    · rw [show (i+2)%3=2 by omega,show (i+1)%3=1 by omega,e]
      cases b <;> cases u <;> rfl
    · rw [show (i+2)%3=0 by omega,show (i+1)%3=2 by omega,e]
      cases b <;> cases u <;> rfl
    · rw [show (i+2)%3=1 by omega,show (i+1)%3=0 by omega,e]
      cases b <;> cases u <;> rfl

private theorem reverse_step (x : Row) (s k : Nat) (v : Nat → Bool)
    (next : ∀ i, i ≤ k → lane x (s+1) i = forward v i) :
    ∀ i, i ≤ k → lane x s i = v i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have eq := next i hi
    match i with
    | 0 | 1 =>
      rw [lane,forward] at eq
      simpa using eq
    | j+2 =>
      rw [lane,forward,ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at eq
      revert eq
      cases lane x s (j+2) <;> cases v (j+2) <;> cases (v (j+1) || v j) <;> decide

/-- Any certified prefix return at tick t+2 suffices. -/
theorem products_of_return (t k : Nat) (b u : Bool) (stripe : Stripe x t)
    (returns : ∀ j, j ≤ k → lane x (t+2) j = initial b u j) :
    ∀ j : Nat, j ≤ k → X x t ((t:Int)-j) = twoBefore b u j := by
  have once := reverse_step x (t+1) k (oneBefore b u)
    (fun i hi => (returns i hi).trans (last_step b u i).symm)
  have twiceBack := reverse_step x t k (twoBefore b u)
    (fun i hi => (once i hi).trans (previous_step b u i).symm)
  intro j hj
  have eq := (physical stripe t j (by omega) (Or.inl (by omega))).trans (twiceBack j hj)
  unfold cone at eq
  rwa [show -(j:Int)+t=t-j by omega] at eq

/-- On a black-starting stripe through t=2^k−2, the k positions west
of the stripe can be prepared to display copies of b, u and their
product on the same future row. Neither exterior tail is constrained. -/
theorem two_holes (k t : Nat) (pos : 1 ≤ k) (time : t+2=2^k)
    (b u : Bool) (west : ∀ j : Nat, 1 ≤ j → j ≤ k → x (-(j:Int)) = initial b u j)
    (stripe : ∀ i : Int, 0 ≤ i → i ≤ t → x i = board i) :
    ∀ j : Nat, j ≤ k → X x t ((t:Int)-j) = twoBefore b u j := by
  have endBlack : board t = true := by
    unfold board
    apply decide_eq_true
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ] at time; omega
  apply products_of_return t k b u ⟨endBlack,stripe⟩
  intro j hj
  have eq := period x k pos 0 j hj
  rw [Nat.zero_add,← time,lane] at eq
  rw [eq]
  by_cases e : j=0
  · subst j
    rw [Int.natCast_zero,Int.neg_zero,stripe _ (by omega) (by omega)]
    rfl
  exact west j (by omega) hj

/-- A finite realization for each of the four choices of (b,u). -/
def prepared (t : Nat) (b u : Bool) : Row := fun i =>
  if i < 0 then initial b u (-i).toNat else if i ≤ t then board i else false

theorem attainable_two (k t : Nat) (pos : 1 ≤ k) (time : t+2=2^k) (b u : Bool) :
    ∀ j : Nat, j ≤ k → X (prepared t b u) t ((t:Int)-j) = twoBefore b u j := by
  apply two_holes k t pos time
  · intro j lo _
    unfold prepared
    rw [ite_eq_left (show -(j:Int)<0 by omega),show (- -(j:Int)).toNat=j by omega]
  · intro i lo hi
    simp [prepared,hi,show ¬ i < 0 by omega]

end PhaseTwo.Fanout

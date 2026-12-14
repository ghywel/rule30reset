import Init

/-!
Rule 30 on the integer line. A t-tick cone based at a has its leftmost
ancestor at a, its rightmost at a+2t, and its output at a+t.
-/

namespace PhaseTwo.Pins

abbrev Row := Int → Bool

def X (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun i => xor (X x t (i-1)) (X x t i || X x t (i+1))

def cone (x : Row) (t : Nat) (a : Int) := X x t (a+t)

theorem step (x : Row) (t : Nat) (a : Int) :
    cone x (t+1) a = xor (cone x t a) (cone x t (a+1) || cone x t (a+2)) := by
  unfold cone
  simp only [X]
  rw [show a+((t+1:Nat):Int)-1=a+t by omega,
      show a+((t+1:Nat):Int)+1=a+2+t by omega,
      show a+((t+1:Nat):Int)=a+1+t by omega]

variable {x y : Row} {a : Int}

theorem same (t : Nat) (h : ∀ i, a ≤ i → i ≤ a+2*t → x i = y i) :
    cone x t a = cone y t a := by
  induction t generalizing a with
  | zero => simpa [cone,X] using h a (by omega) (by omega)
  | succ t ih =>
    rw [step,step,ih (a:=a) (fun i h₁ h₂ => h i h₁ (by omega)),
        ih (a:=a+1) (fun i h₁ h₂ => h i (by omega) (by omega)),
        ih (a:=a+2) (fun i h₁ h₂ => h i (by omega) (by omega))]

/-- Changing only the westernmost input inside a cone flips its output. -/
theorem western (t : Nat) (h : ∀ i, a < i → i ≤ a+2*t → x i = y i) :
    xor (cone x t a) (cone y t a) = xor (x a) (y a) := by
  induction t generalizing a with
  | zero => simp [cone,X]
  | succ t ih =>
    rw [step,step,same (x:=x) (y:=y) (a:=a+1) t (fun i h₁ h₂ => h i (by omega) (by omega)),
        same (x:=x) (y:=y) (a:=a+2) t (fun i h₁ h₂ => h i (by omega) (by omega)),
        ← ih (a:=a) (fun i h₁ h₂ => h i h₁ (by omega))]
    cases cone x t a <;> cases cone y t a <;>
      cases (cone y t (a+1) || cone y t (a+2)) <;> rfl

/-- The only route from the easternmost input to the output. -/
def gate (x : Row) : Nat → Int → Bool
  | 0, _ => true
  | t+1, a => !cone x t (a+1) && gate x t (a+2)

theorem gate_iff (t : Nat) : gate x t a = true ↔
    ∀ s : Nat, s < t → X x s (a+2*t-1-s) = false := by
  induction t generalizing a with
  | zero => simp [gate]
  | succ t ih =>
    rw [gate,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨last,earlier⟩ s hs
      by_cases eq : s=t
      · subst s
        rw [show a+2*((t+1:Nat):Int)-1-t=a+1+t by omega]
        exact last
      rw [show a+2*((t+1:Nat):Int)-1-s=a+2+2*t-1-s by omega]
      exact earlier s (by omega)
    · intro all
      constructor
      · unfold cone
        rw [show a+1+t=a+2*((t+1:Nat):Int)-1-t by omega]
        exact all t (by omega)
      · intro s hs
        rw [show a+2+2*t-1-s=a+2*((t+1:Nat):Int)-1-s by omega]
        exact all s (by omega)

theorem eastern (t : Nat) (h : ∀ i, a ≤ i → i < a+2*t → x i = y i) :
    xor (cone x t a) (cone y t a) =
      (gate x t a && xor (x (a+2*t)) (y (a+2*t))) := by
  induction t generalizing a with
  | zero => simp [cone,X,gate]
  | succ t ih =>
    rw [step,step,gate,
        same (x:=x) (y:=y) (a:=a) t (fun i h₁ h₂ => h i (by omega) (by omega)),
        same (x:=y) (y:=x) (a:=a+1) t (fun i h₁ h₂ => (h i (by omega) (by omega)).symm),
        Bool.and_assoc,show a+2*((t+1:Nat):Int)=a+2+2*t by omega,
        ← ih (a:=a+2) (fun i h₁ h₂ => h i (by omega) (by omega))]
    cases cone y t a <;> cases cone x t (a+1) <;>
      cases cone x t (a+2) <;> cases cone y t (a+2) <;> rfl

/-- With its interior fixed, each positive-height cone is affine in
the two endpoint bits, even when both change at once. -/
theorem endpoints (t : Nat) (ht : 0 < t)
    (h : ∀ i, a < i → i < a+2*t → x i = y i) :
    xor (cone x t a) (cone y t a) = xor (xor (x a) (y a))
      (gate x t a && xor (x (a+2*t)) (y (a+2*t))) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [step,step,gate,
        same (x:=y) (y:=x) (a:=a+1) t (fun i h₁ h₂ => (h i (by omega) (by omega)).symm),
        ← western (x:=x) (y:=y) (a:=a) t (fun i h₁ h₂ => h i (by omega) (by omega)),
        Bool.and_assoc,show a+2*((t+1:Nat):Int)=a+2+2*t by omega,
        ← eastern (x:=x) (y:=y) (a:=a+2) t (fun i h₁ h₂ => h i (by omega) (by omega))]
    cases cone x t a <;> cases cone y t a <;> cases cone x t (a+1) <;>
      cases cone x t (a+2) <;> cases cone y t (a+2) <;> rfl

private theorem uniform (c : Bool) (a : Int) (t : Nat) (ht : 0 < t) :
    cone (fun _ => c) t a = false := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    rw [step]
    by_cases e : t=0
    · subst t
      cases c <;> rfl
    rw [ih a (by omega),ih (a+1) (by omega),ih (a+2) (by omega)]
    rfl

private theorem uniform_gate (c : Bool) (a : Int) (t : Nat) (ht : 0 < t) :
    gate (fun _ => c) t a = !c := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    rw [gate]
    by_cases e : t=0
    · subst t
      cases c <;> rfl
    rw [uniform c _ _ (by omega),ih (a+2) (by omega)]
    rfl

/-- The interior can be skipped at any height. -/
theorem white_gap (t : Nat) (ht : 0 < t)
    (white : ∀ i, a < i → i < a+2*t → x i = false) :
    X x t (a+t) = xor (x a) (x (a+2*t)) := by
  have eq := endpoints (x:=fun _ => false) (y:=x) (a:=a) t ht
    (fun i hi hj => (white i hi hj).symm)
  change cone x t a = _
  simpa [uniform false a t ht,uniform_gate false a t ht] using eq

/-- A black interior blocks the eastern endpoint. -/
theorem black_gap (t : Nat) (ht : 0 < t)
    (black : ∀ i, a < i → i < a+2*t → x i = true) :
    X x t (a+t) = !x a := by
  have eq := endpoints (x:=fun _ => true) (y:=x) (a:=a) t ht
    (fun i hi hj => (black i hi hj).symm)
  change cone x t a = _
  simpa [uniform true a t ht,uniform_gate true a t ht] using eq

/-- The three cells nearest a constant run on its western side. The
run starts at a and has length at least 2t. Coordinates are initial
cone bases, so the three future sites are a+t-1, a+t-2, a+t-3. -/
theorem western_three (t : Nat) (ht : 0 < t) (c : Bool)
    (flat : ∀ i, a ≤ i → i < a+2*t → x i = c) :
    let A := xor (x (a-1)) c
    let B := xor (x (a-2)) c
    let C := xor (x (a-3)) c
    let p := decide (t%2=1)
    let q := xor p c
    cone x t (a-1) = A ∧
    cone x t (a-2) = xor B (q && A) ∧
    cone x t (a-3) = xor (xor C (q && xor A B)) (p && A && B) := by
  induction t with
  | zero => omega
  | succ t ih =>
    dsimp only
    rw [step,step,step,show a-1+1=a by omega,show a-1+2=a+1 by omega,
        show a-2+1=a-1 by omega,show a-2+2=a by omega,
        show a-3+1=a-2 by omega,show a-3+2=a-1 by omega]
    by_cases e : t=0
    · subst t
      have init (i : Int) : cone x 0 i = x i := by simp [cone,X]
      simp only [init,flat a (by omega) (by omega),flat (a+1) (by omega) (by omega)]
      cases c <;> cases x (a-1) <;> cases x (a-2) <;> cases x (a-3) <;> decide
    obtain ⟨h1,h2,h3⟩ := ih (by omega) (fun i hi hj => flat i hi (by omega))
    have dark (i : Int) (hi : a ≤ i) (hj : i ≤ a+1) : cone x t i = false :=
      (same (y:=fun _ => c) t (fun j h k => flat j (by omega) (by omega))).trans
        (uniform c i t (by omega))
    have parity : decide ((t+1)%2=1) = !decide (t%2=1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [h1,h2,h3,dark a (by omega) (by omega),dark (a+1) (by omega) (by omega),parity]
    cases decide (t%2=1) <;> cases c <;>
      cases x (a-1) <;> cases x (a-2) <;> cases x (a-3) <;> decide

theorem even_copies (t : Nat) (even : t%2 = 0)
    (flat : ∀ i, a ≤ i → i < a+2*t → x i = false) :
    cone x t (a-1) = x (a-1) ∧ cone x t (a-2) = x (a-2) ∧
      cone x t (a-3) = x (a-3) := by
  by_cases e : t=0
  · simp [e,cone,X]
  simpa [even] using western_three t (by omega) false flat

/-! A single optional input can reach the target while leaving the
entire output prefix to its west and both following outputs unchanged. -/

/-- At time zero the only possible black sites are −h−1, −h, h+2. -/
def witness (h : Nat) (b : Bool) : Row := fun i =>
  if i = (h:Int)+2 then b else
  if i = -(h:Int) then true else
  if i = -(h:Int)-1 then !decide (h%2=1) else false

theorem witness_agree (h : Nat) (b : Bool) (i : Int) (away : i ≠ (h:Int)+2) :
    witness h b i = witness h false i := by simp [witness,away]

private theorem middle (h : Nat) (b : Bool) :
    X (witness h b) h (-2) = decide (h%2=1) ∧
    X (witness h b) h (-1) = true ∧ X (witness h b) h 0 = true ∧
    X (witness h b) h 1 = false ∧ X (witness h b) h 2 = b ∧
    (b = false → X (witness h b) h 3 = false ∧ X (witness h b) h 4 = false) := by
  by_cases empty : h=0
  · subst h
    cases b <;> decide
  have flat (i : Int) (lo : 1-(h:Int) ≤ i) (hi : i < (h:Int)+2) :
      witness h b i = false := by
    unfold witness
    repeat' split
    all_goals first | rfl | omega
  have fringe := western_three (x:=witness h b) (a:=1-(h:Int)) h (by omega) false
    (fun i lo hi => flat i lo (by omega))
  have left : witness h b (1-(h:Int)-1) = true := by
    unfold witness
    repeat' split
    all_goals first | rfl | omega
  have prev : witness h b (1-(h:Int)-2) = !decide (h%2=1) := by
    unfold witness
    repeat' split
    all_goals first | rfl | omega
  have deep : witness h b (1-(h:Int)-3) = false := by
    unfold witness
    repeat' split
    all_goals first | rfl | omega
  simp only [cone,left,prev,deep,
    show 1-(h:Int)-1+h=0 by omega,show 1-(h:Int)-2+h= -1 by omega,
    show 1-(h:Int)-3+h= -2 by omega] at fringe
  have first : X (witness h b) h (-2) = decide (h%2=1) ∧
      X (witness h b) h (-1) = true ∧ X (witness h b) h 0 = true := by
    revert fringe
    cases decide (h%2=1) <;> intro z <;> exact ⟨z.2.2,z.2.1,z.1⟩
  refine ⟨first.1,first.2.1,first.2.2,?_,?_,?_⟩
  · have eq := white_gap (a:=1-(h:Int)) (x:=witness h b) h (by omega)
      (fun i lo hi => flat i (by omega) (by omega))
    rw [show 1-(h:Int)+h=1 by omega,flat _ (by omega) (by omega),
        flat _ (by omega) (by omega)] at eq
    exact eq
  · have eq := white_gap (a:=2-(h:Int)) (x:=witness h b) h (by omega)
      (fun i lo hi => flat i (by omega) (by omega))
    rw [show 2-(h:Int)+h=2 by omega,flat _ (by omega) (by omega),
        show 2-(h:Int)+2*h=(h:Int)+2 by omega] at eq
    simpa [witness] using eq
  · intro hb
    subst b
    have tail (i : Int) (hi : 1-(h:Int) ≤ i) : witness h false i = false := by
      unfold witness
      repeat' split
      all_goals first | rfl | omega
    have zero (i : Int) (hi : 1 ≤ i) : X (witness h false) h i = false := by
      have eq := white_gap (a:=i-h) (x:=witness h false) h (by omega)
        (fun j lo _ => tail j (by omega))
      rw [show i-(h:Int)+h=i by omega,tail _ (by omega),tail _ (by omega)] at eq
      exact eq
    exact ⟨zero 3 (by omega),zero 4 (by omega)⟩

private theorem finish (h : Nat) (b u : Bool) (x : Row)
    (w : X x h (-2) = u) (v : X x h (-1) = true) (c : X x h 0 = true)
    (r : X x h 1 = false) (z : X x h 2 = b)
    (tail : b = false → X x h 3 = false ∧ X x h 4 = false) :
    X x (h+2) 0 = xor u b ∧ X x (h+2) 1 = true ∧ X x (h+2) 2 = true := by
  have l : X x (h+1) (-1) = !u := by
    change xor (X x h (-2)) (X x h (-1) || X x h 0) = _
    rw [w,v,c,Bool.true_or,Bool.xor_true]
  have a : X x (h+1) 0 = false := by
    change xor (X x h (-1)) (X x h 0 || X x h 1) = _
    rw [v,c]; rfl
  have d : X x (h+1) 1 = !b := by
    change xor (X x h 0) (X x h 1 || X x h 2) = _
    rw [c,r,z]; cases b <;> rfl
  have e : X x (h+1) 2 = b := by
    change xor (X x h 1) (X x h 2 || X x h 3) = _
    rw [r,z]
    cases b with
    | false => rw [(tail rfl).1]; rfl
    | true => rfl
  have f : (X x (h+1) 2 || X x (h+1) 3) = b := by
    rw [e]
    cases b with
    | true => rfl
    | false =>
      change (false || xor (X x h 2) (X x h 3 || X x h 4)) = false
      rw [z,(tail rfl).1,(tail rfl).2]; rfl
  change xor (X x (h+1) (-1)) (X x (h+1) 0 || X x (h+1) 1) = xor u b ∧
    xor (X x (h+1) 0) (X x (h+1) 1 || X x (h+1) 2) = true ∧
    xor (X x (h+1) 1) (X x (h+1) 2 || X x (h+1) 3) = true
  rw [f,l,a,d,e]
  cases u <;> cases b <;> decide

/-- At every height h+2 both future rows read 11 immediately to the
east of zero. The target itself carries the optional bit, up to parity. -/
theorem witness_image (h : Nat) (b : Bool) :
    X (witness h b) (h+2) 0 = xor (decide (h%2=1)) b ∧
    X (witness h b) (h+2) 1 = true ∧ X (witness h b) (h+2) 2 = true := by
  obtain ⟨u,v,c,r,z,tail⟩ := middle h b
  exact finish h b _ _ u v c r z tail

/-- Knowledge of the full earlier row except site h+2 and of the entire
future row through site 2 except site zero need not determine that cell. -/
theorem mirage (h : Nat) :
    (∀ i, i ≠ (h:Int)+2 → witness h false i = witness h true i) ∧
    (∀ i, i ≤ 2 → i ≠ 0 →
      X (witness h false) (h+2) i = X (witness h true) (h+2) i) ∧
    X (witness h false) (h+2) 0 ≠ X (witness h true) (h+2) 0 := by
  obtain ⟨z₀,o₀,t₀⟩ := witness_image h false
  obtain ⟨z₁,o₁,t₁⟩ := witness_image h true
  refine ⟨fun i hi => (witness_agree h true i hi).symm,?_,?_⟩
  · intro i le ne
    have : i=1 ∨ i=2 ∨ i<0 := by omega
    rcases this with e | e | e
    · subst i; exact o₀.trans o₁.symm
    · subst i; exact t₀.trans t₁.symm
    have eq := same (x:=witness h false) (y:=witness h true)
      (a:=i-((h+2:Nat):Int)) (h+2) (fun j _ hj => (witness_agree h true j (by omega)).symm)
    unfold cone at eq
    rwa [show i-((h+2:Nat):Int)+(h+2:Nat)=i by omega] at eq
  · rw [z₀,z₁]
    cases decide (h%2=1) <;> decide

end PhaseTwo.Pins

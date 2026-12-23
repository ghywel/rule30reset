module
public import White
/-! Read the eventual wheel at the edge of the settled strip. -/
@[expose] public section
namespace Rule30.Paired.Choice
set_option autoImplicit false

abbrev Word := Nat → Bool
variable {x : Grid} {B c C : Word} {T : Nat}

def Settled (x : Grid) (B : Word) (T : Nat) : Prop :=
  ∀ t, T ≤ t → x t 2 = B t ∧ x t 3 = xor (B t) (B (t+1))

def Integrates (B C : Word) : Prop :=
  ∀ t, C (t+1) = xor (B t) (C t)

def readBit (a q r z : Bool) : Bool := (a == q) && (r || z)

def forecast (x : Grid) (c : Word) (t : Nat) : Bool :=
  readBit (x t 2) (x t 1) (x t 0) (c t)

theorem step (a b q r z : Bool) :
    readBit b (xor (xor a b) (a || q)) (xor a (q || r)) (xor q (r || z)) =
    xor a (readBit a q r z) := by
  cases a <;> cases b <;> cases q <;> cases r <;> cases z <;> rfl

theorem transport (l : Law x) (ch : Child x c) (s : Settled x B T)
    (t : Nat) (h : T ≤ t) :
    forecast x c (t+1) = xor (B t) (forecast x c t) := by
  unfold forecast
  rw [(s (t+1) (by omega)).1,l t 1,l t 0,ch]
  change readBit _ (xor (x t 3) (x t 2 || _)) (xor (x t 2) _) _ = _
  rw [(s t h).1,(s t h).2]
  exact step _ _ _ _ _

theorem locks (l : Law x) (s : Settled x B T)
    (i j : Nat) (hi : T ≤ i) (hj : i < j) (bi : B i = true) (bj : B j = true) :
    ∀ t, j < t → x t 1 = B t ∧ x t 0 = false := by
  have aux (t : Nat) (h : T ≤ t) (u : x t 1 = B t ∨ B t = true) :
      x (t+1) 1 = B (t+1) := by
    rw [l t 1]
    change xor (x t 3) (x t 2 || x t 1) = _
    rw [(s t h).1,(s t h).2]
    rcases u with e|e
    · rw [e]
      cases B t <;> cases B (t+1) <;> rfl
    · rw [e]
      cases B (t+1) <;> rfl
  have q (t : Nat) (h : i < t) : x t 1 = B t := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases e : i = t
      · subst t
        exact aux i hi (.inr bi)
      · exact aux t (by omega) (.inl (ih (by omega)))
  intro t ht
  refine ⟨q _ (by omega),?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [l t 0]
    change xor (x t 2) (x t 1 || x t 0) = false
    rw [(s t (by omega)).1,q t (by omega)]
    by_cases e : j = t
    · subst t
      rw [bj]
      rfl
    · rw [ih (by omega)]
      cases B t <;> rfl

/-- The first two black ticks of B from the checkpoint suffice.
A candidate integrated wheel agrees forever after the second tick
exactly when its checkpoint bit passes the four-cell test. -/
theorem selection (l : Law x) (ch : Child x c) (s : Settled x B T)
    (w : Integrates B C) (i j : Nat) (hi : T ≤ i) (hj : i < j)
    (bi : B i = true) (bj : B j = true) (t : Nat) (ht : j < t) :
    c t = C t ↔ forecast x c T = C T := by
  have agree (n : Nat) : forecast x c (T+n) = C (T+n) ↔ forecast x c T = C T := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.add_succ,transport l ch s _ (by omega),w,← ih]
      cases B (T+n) <;> simp
  have atT := agree (t-T)
  rw [Nat.add_sub_of_le (show T ≤ t by omega)] at atT
  rw [← atT]
  obtain ⟨e,d⟩ := locks l s i j hi hj bi bj t ht
  simp [forecast,readBit,e,d,(s t (by omega)).1]

/-- At the previous tick, the furthest remaining discrepancy is
at distance three. The next two western sites already agree.
The equalities for the healed sites express just one update. -/
theorem third (a b l m n q r : Bool)
    (wm : m = (a && !b)) (err : l ≠ xor a b)
    (heal3 : xor n (m || l) = xor n (m || xor a b))
    (heal2 : xor m (l || q) = b) :
    a = true ∧ b = false ∧ l = false ∧ q = true ∧
      xor l (q || r) = true := by
  subst m
  cases a <;> cases b <;> cases l <;> cases n <;> cases q <;>
    simp_all

/-- From a zero phase with the first neighbour wrong the mismatch
persists through the first 1 of B. The fork is black from the next tick.
Its last black and the selection of a zero run are thus forecast. -/
theorem zeroRun (l : Law x) (ch : Child x c) (s : Settled x B T)
    (q : x T 1 = true) (k : Nat) (pos : 0 < k)
    (zeros : ∀ n, n < k → B (T+n) = false) (endBit : B (T+k) = true) :
    (∀ n, n ≤ k → forecast x c (T+n) = false) ∧
    (∀ n, 0 < n → n ≤ k → x (T+n) 0 = true) ∧
    (∀ n, T+k < n → x n 0 = false) := by
  have run (n : Nat) (h : n ≤ k) : x (T+n) 1 ≠ B (T+n) ∧
      (0 < n → x (T+n) 0 = true) ∧ forecast x c (T+n) = false := by
    induction n with
    | zero =>
      have b := zeros 0 pos
      simp [forecast,readBit,q,(s T (by omega)).1,show B T = false from b]
    | succ n ih =>
      have b := zeros n (by omega)
      obtain ⟨e,_,f⟩ := ih (by omega)
      rw [b] at e
      have g : x (T+n) 1 = true := by cases u : x (T+n) 1 <;> simp_all
      rw [Nat.add_succ,transport l ch s _ (by omega),f,l (T+n) 1,l (T+n) 0]
      simp [(s (T+n) (by omega)).1,(s (T+n) (by omega)).2,g,b]
  refine ⟨fun n h => (run n h).2.2,fun n a h => (run n h).2.1 a,?_⟩
  have after (n : Nat) (h : T+k < n) : x n 1 = B n ∧ x n 0 = false := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [l n 1,l n 0]
      by_cases e : T+k = n
      · subst n
        simp [(s (T+k) (by omega)).1,(s (T+k) (by omega)).2,endBit,(run k (by omega)).2.1 pos]
      · obtain ⟨u,v⟩ := ih (by omega)
        simp [(s n (by omega)).1,(s n (by omega)).2,u,v]
        cases B n <;> cases B (n+1) <;> rfl
  exact fun n h => (after n h).2

/-- A clock bit tracking the parity of the remaining run of ones
allows us to stop one site farther west. -/
def RunParity (B H : Word) : Prop :=
  ∀ t, H t = (B t && !H (t+1))

def Early (x : Grid) (B : Word) (T : Nat) : Prop :=
  ∀ t, T ≤ t → x t 3 = xor (B t) (B (t+1)) ∧ x t 4 = (B t && !B (t+1))

def earlier (b h a q r z : Bool) : Bool :=
  if a == b then readBit a q r z else b && xor q h

def predict (x : Grid) (B H c : Word) (t : Nat) : Bool :=
  earlier (B t) (H t) (x t 2) (x t 1) (x t 0) (c t)

theorem stepEarly (b d h a q r z : Bool) :
    earlier d h (xor (b && !d) (xor b d || a)) (xor (xor b d) (a || q))
      (xor a (q || r)) (xor q (r || z)) =
      xor b (earlier b (b && !(d && h)) a q r z) := by
  cases b <;> cases d <;> cases h <;> cases a <;>
    cases q <;> cases r <;> cases z <;> rfl

theorem transportEarly {H : Word} (l : Law x) (ch : Child x c)
    (s : Early x B T) (clock : RunParity B H) (t : Nat) (ht : T ≤ t) :
    predict x B H c (t+1) = xor (B t) (predict x B H c t) := by
  unfold predict
  rw [l t 2,l t 1,l t 0,ch,clock t]
  change earlier _ _ (xor (x t 4) (x t 3 || x t 2)) (xor (x t 3) (x t 2 || x t 1))
    (xor (x t 2) (x t 1 || x t 0)) _ = _
  rw [(s t ht).1,(s t ht).2]
  have e : (B (t+1) && H (t+1)) = H (t+1) := by
    rw [clock (t+1)]
    cases B (t+1) <;> rfl
  have h := stepEarly (B t) (B (t+1)) (H (t+1)) (x t 2) (x t 1) (x t 0) (c t)
  rw [e] at h
  exact h

theorem afterChange (l : Law x) (s : Early x B T) (i : Nat)
    (hi : T ≤ i) (changeBit : B i ≠ B (i+1)) : Settled x B (i+1) := by
  intro t h
  refine ⟨?_,(s t (by omega)).1⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [l t 2]
    change xor (x t 4) (x t 3 || x t 2) = _
    rw [(s t (by omega)).1,(s t (by omega)).2]
    by_cases e : i = t
    · subst i
      cases a : B t <;> cases b : B (t+1) <;> simp_all
    · rw [ih (by omega)]
      cases B t <;> cases B (t+1) <;> rfl

theorem selectionEarly {H : Word} (l : Law x) (ch : Child x c)
    (s : Early x B T) (clock : RunParity B H) (w : Integrates B C)
    (m i j : Nat) (hm : T ≤ m) (diff : B m ≠ B (m+1))
    (hi : m < i) (hj : i < j) (bi : B i = true) (bj : B j = true)
    (t : Nat) (ht : j < t) :
    c t = C t ↔ predict x B H c T = C T := by
  have post := afterChange l s m hm diff
  rw [selection l ch post w i j hi hj bi bj t ht]
  have agree (n : Nat) : predict x B H c (T+n) = C (T+n) ↔ predict x B H c T = C T := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.add_succ,transportEarly l ch s clock _ (by omega),w,← ih]
      cases B (T+n) <;> simp
  have eq := agree (m+1-T)
  rw [Nat.add_sub_of_le (show T ≤ m+1 by omega)] at eq
  rw [← eq]
  simp [forecast,predict,earlier,(post (m+1) (by omega)).1]

/-- The west is now only settled through distance four. -/
def West (x : Grid) (B : Word) (T : Nat) : Prop :=
  ∀ t, T ≤ t → x t 4 = (B t && !B (t+1)) ∧ x t 5 = xor (B t) (B (t+2))

def Fall (B : Word) (t : Nat) : Prop := B t = true ∧ B (t+1) = false

/-- Parity of the next black run, counting the current suffix when
already black. At its last black this parity is one. -/
def NextRun (B K : Word) : Prop :=
  ∀ t, K t = if B t && !B (t+1) then true else xor (B t) (K (t+1))

theorem thirdUpdate (l : Law x) (s : West x B T) (t : Nat) (ht : T ≤ t) :
    x (t+1) 3 = xor (B (t+1)) (B (t+2)) ↔
    x t 3 = xor (B t) (B (t+1)) ∨ Fall B t := by
  rw [l t 3]
  change (xor (x t 5) (x t 4 || x t 3) = _) ↔ _
  rw [(s t ht).1,(s t ht).2]
  unfold Fall
  cases B t <;> cases B (t+1) <;> cases B (t+2) <;> cases x t 3 <;> decide

theorem afterFall (l : Law x) (s : West x B T) (m : Nat)
    (hm : T ≤ m) (fall : Fall B m) : Early x B (m+1) := by
  intro t ht
  refine ⟨?_,(s t (by omega)).1⟩
  induction t with
  | zero => omega
  | succ t ih =>
    apply (thirdUpdate l s t (by omega)).2
    by_cases e : t = m
    · exact .inr (e.symm ▸ fall)
    · exact .inl (ih (by omega))

/-- A discrepancy at distance three, with the west through distance
four settled, makes all four nearer bits irrelevant. -/
theorem forced {H K : Word} (l : Law x) (ch : Child x c) (s : West x B T)
    (clock : RunParity B H) (next : NextRun B K) (w : Integrates B C)
    (err : x T 3 ≠ xor (B T) (B (T+1)))
    (m : Nat) (hm : T ≤ m) (fall : Fall B m)
    (first : ∀ t, T ≤ t → t < m → ¬ Fall B t)
    (n i j : Nat) (hn : m < n) (diff : B n ≠ B (n+1))
    (hi : n < i) (hj : i < j) (bi : B i = true) (bj : B j = true)
    (t : Nat) (ht : j < t) : c t = C t ↔ C T = K T := by
  have still (r : Nat) (hr : T ≤ r) (le : r ≤ m) :
      x r 3 ≠ xor (B r) (B (r+1)) := by
    induction r with
    | zero =>
      have e : T = 0 := by omega
      exact e ▸ err
    | succ r ih =>
      by_cases e : T = r+1
      · exact e ▸ err
      · intro h
        exact ((thirdUpdate l s r (by omega)).1 h).elim
          (ih (by omega) (by omega)) (first r (by omega) (by omega))
  have shift (r : Nat) (le : T+r ≤ m) : C (T+r) = K (T+r) ↔ C T = K T := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have no := first (T+r) (by omega) (by omega)
      have u : (B (T+r) && !B (T+r+1)) = false := by
        unfold Fall at no
        cases a : B (T+r) <;> cases b : B (T+r+1) <;> simp_all
      rw [Nat.add_succ,← ih (by omega),w (T+r),next (T+r),u]
      cases B (T+r) <;> simp
  have eq := shift (m-T) (by omega)
  rw [Nat.add_sub_of_le hm] at eq
  have u := still m hm (by omega)
  have a := fall.1
  have b := fall.2
  have v : x m 3 = false := by simpa [a,b] using u
  have z : predict x B H c (m+1) = false := by
    unfold predict
    rw [l m 2,l m 1]
    change earlier _ _ (xor (x m 4) (x m 3 || x m 2)) (xor (x m 3) (x m 2 || x m 1)) _ _ = _
    rw [(s m hm).1,v,a,b]
    cases x m 2 <;> cases x m 1 <;> rfl
  rw [selectionEarly l ch (afterFall l s m hm fall) clock w n i j hn diff hi hj bi bj t ht,
      z,← eq,w m,next m,a,b]
  cases C m <;> simp

end Rule30.Paired.Choice

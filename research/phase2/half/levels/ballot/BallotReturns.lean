module

public import LeadReturns

/-! Departures and arrivals can be sought independently, at arbitrary leads. -/
@[expose] public section
namespace Ruliology.CellularAutomata.BallotReturns
open Rule30Prize LeadReturns

abbrev Walk := Nat → Int
def flip (d : Walk) : Walk := fun t => -d t
def Slow (d : Walk) : Prop := ∀ i, d (i+1) ≤ d i+1 ∧ d i ≤ d (i+1)+1
def Out (d : Walk) (a B : Nat) : Prop := ∀ i, a < i → i ≤ a+B → d a < d i
def Back (d : Walk) (b B : Nat) : Prop :=
  B ≤ b ∧ ∀ i, i < b → b ≤ i+B → d b < d i
def Above (d : Walk) (a b : Nat) : Prop :=
  a < b ∧ d a = d b ∧ ∀ i, a < i → i < b → d a < d i
def Long (d : Walk) (T B : Nat) : Prop :=
  ∃ a b, T ≤ a ∧ a+B < b ∧ Excursion d a b
def Separate (d : Walk) : Prop :=
  (∀ B, ∃ a, Out d a B) ∧ (∀ B, ∃ b, Back d b B)
def Wins (d : Walk) (B : Nat) : Prop :=
  ∀ T, ∃ a, T ≤ a ∧ (Out d a B ∨ Back (flip d) (a+B) B)

variable {d : Walk} {T a b B : Nat}

theorem slow_lead (f : Nat → Bool) : Slow (lead f) := by
  intro i
  rw [lead_succ]
  cases f i <;> simp <;> omega

theorem Slow.neg (s : Slow d) : Slow (flip d) := by
  intro i
  have := s i
  unfold flip
  omega

theorem negate (h : Excursion d a b) : Excursion (flip d) a b := by
  obtain ⟨l,e,h|h⟩ := h
  · refine ⟨l,by unfold flip; omega,.inr ?_⟩
    intro t ht lt
    have := h t ht lt
    unfold flip
    omega
  · refine ⟨l,by unfold flip; omega,.inl ?_⟩
    intro t ht lt
    have := h t ht lt
    unfold flip
    omega

theorem opposite (h : Long (flip d) T B) : Long d T B := by
  obtain ⟨a,b,l,u,e⟩ := h
  have h' := negate e
  have eq : flip (flip d) = d := by funext i; simp [flip]
  rw [eq] at h'
  exact ⟨a,b,l,u,h'⟩

private theorem first {P : Nat → Prop} (h : P b) :
    ∃ j, j ≤ b ∧ P j ∧ ∀ i, i < j → ¬ P i := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases p : ∃ i, i < b ∧ P i
    · obtain ⟨i,l,q⟩ := p
      obtain ⟨j,v,w,r⟩ := ih i l q
      exact ⟨j, by omega, w, r⟩
    · exact ⟨b, Nat.le_refl _, h, fun i l q => p ⟨i,l,q⟩⟩

private theorem last {P : Nat → Prop} (h : ∃ i, i < b ∧ P i) :
    ∃ j, j < b ∧ P j ∧ ∀ i, j < i → i < b → ¬ P i := by
  induction b with
  | zero => obtain ⟨_,l,_⟩ := h; omega
  | succ b ih =>
    by_cases p : P b
    · exact ⟨b,by omega,p,fun i l r => by omega⟩
    · obtain ⟨i,l,q⟩ := h
      have : i ≠ b := fun e => p (e ▸ q)
      obtain ⟨j,v,w,r⟩ := ih ⟨i,by omega,q⟩
      refine ⟨j,by omega,w,?_⟩
      intro t lt ht pt
      have : t ≠ b := fun e => p (e ▸ pt)
      exact r t lt (by omega) pt

theorem depart (s : Slow d) (pos : 0 < B) (o : Out d a B) (l : a < b) (e : d b ≤ d a) :
    ∃ j, a+B < j ∧ j ≤ b ∧ Above d a j := by
  obtain ⟨j,u,⟨v,w⟩,r⟩ := first (P := fun i => a < i ∧ d i ≤ d a) (b:=b) ⟨l,e⟩
  have hi (i) (p : a < i) (q : i < j) : d a < d i := by
    have h := r i q
    omega
  have step := s (j-1)
  rw [show j-1+1=j by omega] at step
  have g : a+B < j := Nat.lt_of_not_ge (fun h => Int.not_lt.mpr w (o j v h))
  have := hi (j-1) (by omega) (by omega)
  exact ⟨j, g, u, v, by omega, hi⟩

theorem arrive (s : Slow d) (pos : 0 < B) (r : Back d b B) (l : a < b) (e : d a ≤ d b) :
    ∃ i, a ≤ i ∧ i+B < b ∧ Above d i b := by
  obtain ⟨i,u,⟨v,w⟩,q⟩ := last (P := fun t => a ≤ t ∧ d t ≤ d b)
    (b:=b) ⟨a,l,by omega,e⟩
  have hi (j) (p : i < j) (h : j < b) : d b < d j := by
    have := q j p h
    omega
  have g : i+B < b := Nat.lt_of_not_ge (fun h => Int.not_lt.mpr w (r.2 i u h))
  have step := s i
  have := hi (i+1) (by omega) (by omega)
  have eq : d i = d b := by omega
  exact ⟨i,v,g,u,eq,fun j p h => by rw [eq]; exact hi j p h⟩

/-- A departure and an arrival need neither equal levels nor disjoint test windows. -/
theorem link (s : Slow d) (pos : 0 < B) (o : Out d a B) (r : Back d b B)
    (gap : a+B < b) :
    (∃ j, a+B < j ∧ j ≤ b ∧ Above d a j) ∨ (∃ i, a ≤ i ∧ i+B < b ∧ Above d i b) := by
  rcases Int.le_total (d b) (d a) with e|e
  · exact .inl (depart s pos o (by omega) e)
  · exact .inr (arrive s pos r (by omega) e)

theorem Above.exc (h : Above d a b) : Excursion d a b := ⟨h.1,h.2.1,.inl h.2.2⟩

theorem anywhere (s : Slow d) (h : Separate d) (B : Nat) : Long d 0 B := by
  obtain ⟨a,o⟩ := h.1 (B+1)
  obtain ⟨b,r⟩ := h.2 (a+(B+1)+1)
  have g := r.1
  have r' : Back d b (B+1) := ⟨by omega,fun i l u => r.2 i l (by omega)⟩
  rcases link s (by omega) o r' (by omega) with ⟨j,v,_,e⟩|⟨i,_,v,e⟩
  · exact ⟨a,j,by omega,by omega,e.exc⟩
  · exact ⟨i,b,by omega,by omega,e.exc⟩

theorem no_earlier (e : Excursion d a b) {j : Nat} (v : a < j) (eq : d a = d j) :
    b ≤ j := by
  apply Nat.le_of_not_gt
  intro l
  rcases e.2.2 with h|h <;> have := h j v l <;> omega

theorem late (h : ∀ B, Long d 0 B) : ∀ T B, Long d T B := by
  intro T
  induction T with
  | zero => exact h
  | succ T ih =>
    intro B
    by_cases p : ∃ j, Excursion d T j
    · obtain ⟨j,t⟩ := p
      obtain ⟨a,b,v,g,e⟩ := ih (B+j)
      have : a ≠ T := by
        intro eq
        subst a
        have := no_earlier e t.1 t.2.1
        omega
      exact ⟨a,b,by omega,by omega,e⟩
    · obtain ⟨a,b,v,g,e⟩ := ih B
      have : a ≠ T := by intro eq; subst a; exact p ⟨b,e⟩
      exact ⟨a,b,by omega,g,e⟩

private theorem split_above (h : ∀ B, ∃ a b, a+B < b ∧ Above d a b) :
    Separate d := by
  constructor
  · intro B
    obtain ⟨a,b,v,e⟩ := h B
    exact ⟨a,fun i l u => e.2.2 i l (by omega)⟩
  · intro B
    obtain ⟨a,b,v,e⟩ := h B
    exact ⟨b,by omega,fun i l u => by rw [← e.2.1]; exact e.2.2 i (by omega) l⟩

/-- Only one of the two signs has to work. The two searches have unrelated dates. -/
theorem separate_iff (s : Slow d) :
    (∀ T B, Long d T B) ↔ Separate d ∨ Separate (flip d) := by
  constructor
  · intro h
    by_cases p : ∀ B, ∃ a b, a+B < b ∧ Above d a b
    · exact .inl (split_above p)
    · apply Or.inr
      apply split_above
      intro B
      apply Classical.byContradiction
      intro q
      apply p
      intro C
      obtain ⟨a,b,_,l,⟨v,e,r|r⟩⟩ := h 0 (B+C)
      · exact ⟨a,b,by omega,v,e,r⟩
      · apply False.elim
        apply q
        refine ⟨a,b,by omega,v,by unfold flip; omega,?_⟩
        intro i u w
        have := r i u w
        unfold flip
        omega
  · rintro (h|h)
    · exact late (anywhere s h)
    · exact late (fun B => opposite (anywhere s.neg h B))

theorem problem1_of_separate (h : Separate (lead center) ∨ Separate (flip (lead center))) :
    Problem1 := problem1_of_returns ((separate_iff (slow_lead center)).mpr h)

/-! The local version at one fixed scale. -/

private theorem speedUp (s : Slow d) (l : a ≤ b) : d b ≤ d a + (b-a : Nat) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have := s (a+k)
    omega

/-- With no long completed return, every forward winner is a permanent departure
and every reverse winner is a record relative to the entire tail. -/
theorem permanent (s : Slow d) (pos : 0 < B) (n : ¬ Long d T B)
    (l : T ≤ a) (o : Out d a B) (u : a < b) : d a < d b := by
  apply Int.lt_of_not_ge
  intro e
  obtain ⟨j,g,_,r⟩ := depart s pos o u e
  exact n ⟨a,j,l,g,r.exc⟩

theorem record (s : Slow d) (pos : 0 < B) (n : ¬ Long d T B)
    (l : T ≤ a) (r : Back (flip d) b B) (u : a < b) : d a < d b := by
  apply Int.lt_of_not_ge
  intro e
  obtain ⟨j,v,g,h⟩ := arrive s.neg pos r u (by unfold flip; omega)
  exact n (opposite ⟨j,b,by omega,g,h.exc⟩)

theorem high (s : Slow d) (pos : 0 < B) (n : ¬ Long d T B) (w : Wins d B)
    (L : Int) : ∃ i, T ≤ i ∧ L < d i := by
  by_cases f : ∀ t, ∃ j, t ≤ j ∧ Out d j B
  · obtain ⟨j,v,u⟩ := f T
    have grow (k : Nat) : ∃ i, T ≤ i ∧ Out d i B ∧ d j+k ≤ d i := by
      induction k with
      | zero => exact ⟨j,v,u,by omega⟩
      | succ k ih =>
        obtain ⟨i,l,p,r⟩ := ih
        obtain ⟨m,q,g⟩ := f (i+1)
        have := permanent s pos n l p (b:=m) (by omega)
        exact ⟨m,by omega,g,by omega⟩
    obtain ⟨i,l,_,p⟩ := grow ((L-d j).toNat+1)
    exact ⟨i,l,by omega⟩
  · have r (t : Nat) : ∃ j, t < j ∧ Back (flip d) j B := by
      apply Classical.byContradiction
      intro q
      apply f
      intro m
      obtain ⟨j,g,h|h⟩ := w (m+t+1)
      · exact ⟨j,by omega,h⟩
      · exact False.elim (q ⟨j+B,by omega,h⟩)
    have grow (k : Nat) : ∃ i, T ≤ i ∧ d T+k ≤ d i := by
      induction k with
      | zero => exact ⟨T,by omega,by omega⟩
      | succ k ih =>
        obtain ⟨i,l,p⟩ := ih
        obtain ⟨m,q,g⟩ := r i
        have := record s pos n l g q
        exact ⟨m,by omega,by omega⟩
    obtain ⟨i,l,p⟩ := grow ((L-d T).toNat+1)
    exact ⟨i,l,by omega⟩

theorem wins_force (s : Slow d) (pos : 0 < B) (w : Wins d B) (v : Wins (flip d) B) :
    Long d T B := by
  apply Classical.byContradiction
  intro n
  obtain ⟨k,l,g⟩ := high s pos n w (d T+B)
  have tk : T < k := by
    by_cases h : T = k
    · subst k; omega
    · omega
  obtain ⟨a,u,⟨z,m⟩,q⟩ := last (P:=fun i => T ≤ i ∧ d i ≤ d T) (b:=k) ⟨T,tk,by omega,by omega⟩
  have h := speedUp s (Nat.le_of_lt u)
  have o : Out d a B := by
    intro i r p
    have := q i r (by omega)
    omega
  have n' : ¬ Long (flip d) a B := by
    intro f
    obtain ⟨i,j,w',l',e⟩ := opposite f
    exact n ⟨i,j,by omega,l',e⟩
  obtain ⟨j,t,e⟩ := high s.neg pos n' v (-d a)
  unfold flip at e
  have : a < j := by
    by_cases p : a = j
    · subst j; omega
    · omega
  have := permanent s pos n z o this
  omega

theorem wins_of_long (h : ∀ T, Long d T B) : Wins d B := by
  intro T
  obtain ⟨a,b,l,u,⟨_,eq,g|g⟩⟩ := h T
  · exact ⟨a,l,.inl (fun i p q => g i p (by omega))⟩
  · refine ⟨b-B,by omega,.inr ?_⟩
    rw [show b-B+B=b by omega]
    refine ⟨by omega,?_⟩
    intro i p q
    have := g i (by omega) p
    unfold flip
    omega

theorem wins_iff (s : Slow d) (pos : 0 < B) :
    (∀ T, Long d T B) ↔ Wins d B ∧ Wins (flip d) B := by
  constructor
  · intro h
    refine ⟨wins_of_long h,wins_of_long ?_⟩
    intro T
    obtain ⟨a,b,l,u,e⟩ := h T
    exact ⟨a,b,l,u,negate e⟩
  · exact fun ⟨w,v⟩ _ => wins_force s pos w v

theorem problem1_of_wins (h : ∀ B, 0 < B → Wins (lead center) B ∧ Wins (flip (lead center)) B) :
    Problem1 := by
  apply problem1_of_returns
  intro T B
  obtain ⟨a,b,l,u,e⟩ := (wins_iff (slow_lead center) (B:=B+1) (by omega)).mpr
    (h _ (by omega)) T
  exact ⟨a,b,l,by omega,e⟩

/-! Opposite swings can even be unordered when we ask about height. -/

def Gain (d : Walk) (N H : Nat) : Prop :=
  ∃ a b, a < b ∧ b ≤ N ∧ d a+H ≤ d b

def Deep (d : Walk) (N H : Nat) : Prop :=
  ∃ a m b, a < m ∧ m < b ∧ b ≤ N ∧ Excursion d a b ∧
    (d a+H ≤ d m ∨ d m+H ≤ d a)

variable {N H : Nat}

private theorem invertDeep (e : Deep (flip d) N H) : Deep d N H := by
  obtain ⟨a,m,b,l,u,r,t,w⟩ := e
  have g := negate t
  rw [show flip (flip d) = d by funext i; simp [flip]] at g
  unfold flip at w
  exact ⟨a,m,b,l,u,r,g,by omega⟩

private theorem peak (s : Slow d) (pos : 0 < H) {m : Nat} (l : a < m)
    (u : m < b) (r : b ≤ N) (v : d a+H ≤ d m) (w : d b+H ≤ d m) :
    Deep d N H := by
  obtain ⟨i,h,p,t⟩ := last (P:= fun k => d k+H ≤ d m) (b:=m) ⟨a,l,v⟩
  obtain ⟨j,q,⟨f,g⟩,z⟩ := first (P:=fun k => m < k ∧ d k+H ≤ d m) (b:=b) ⟨u,w⟩
  have inside (k) (e : i < k) (y : k < j) : d m < d k+H := by
    have x := t k e
    have x' := z k y
    rcases Nat.lt_trichotomy k m with a|a|a
    · have := x a; omega
    · subst k; omega
    · omega
  have left := inside (i+1) (by omega) (by omega)
  have right := inside (j-1) (by omega) (by omega)
  have si := s i
  have sj := s (j-1)
  rw [show j-1+1=j by omega] at sj
  refine ⟨i,m,j,h,f,by omega,⟨by omega,by omega,.inl ?_⟩,.inl p⟩
  intro k e y
  have := inside k e y
  omega

private theorem ordered (s : Slow d) (pos : 0 < H) {c e : Nat}
    (l : a < b) (u : b ≤ N) (x : d a+H ≤ d b)
    (v : c < e) (r : e ≤ N) (y : d e+H ≤ d c) (ac : a ≤ c) : Deep d N H := by
  by_cases h : d a+H ≤ d c
  · have lt : a < c := by
      by_cases p : a=c
      · subst c; omega
      · omega
    exact peak s pos lt v r h y
  · rcases Nat.lt_or_ge e b with t|t
    · exact invertDeep (peak s.neg pos v t u (by unfold flip; omega) (by unfold flip; omega))
    · have lt : b < e := by
        by_cases p : b=e
        · subst b; omega
        · omega
      exact peak s pos l lt r x (by omega)

/-- The greatest completed height equals the smaller of the largest gain and loss. -/
theorem height_iff (s : Slow d) (pos : 0 < H) :
    Deep d N H ↔ Gain d N H ∧ Gain (flip d) N H := by
  constructor
  · rintro ⟨a,m,b,l,u,r,t,w⟩
    have := t.2.1
    rcases w with w|w
    · exact ⟨⟨a,m,l,by omega,w⟩,⟨m,b,u,r,by unfold flip; omega⟩⟩
    · exact ⟨⟨m,b,u,r,by omega⟩,⟨a,m,l,by omega,by unfold flip; omega⟩⟩
  · rintro ⟨⟨a,b,l,u,x⟩,⟨c,e,v,r,y⟩⟩
    unfold flip at y
    rcases Nat.le_total a c with h|h
    · exact ordered s pos l u x v r (by omega) h
    · exact invertDeep (ordered s.neg pos v r (by unfold flip; omega)
        l u (by unfold flip; omega) h)

theorem duration (s : Slow d) (h : Deep d N H) :
    ∃ a b, a+2*H ≤ b ∧ b ≤ N ∧ Excursion d a b := by
  obtain ⟨a,m,b,l,u,r,e,w⟩ := h
  have := e.2.1
  have h1 := speedUp s (Nat.le_of_lt l)
  have h2 := speedUp s (Nat.le_of_lt u)
  have h3 := speedUp s.neg (Nat.le_of_lt l)
  have h4 := speedUp s.neg (Nat.le_of_lt u)
  unfold flip at h3 h4
  exact ⟨a,b,by omega,r,e⟩

theorem problem1_of_swings (up : ∀ H, ∃ N, Gain (lead center) N H)
    (down : ∀ H, ∃ N, Gain (flip (lead center)) N H) : Problem1 := by
  apply problem1_of_returns
  apply late
  intro B
  obtain ⟨N,a,b,l,u,v⟩ := up (B+1)
  obtain ⟨M,c,e,w,g,h⟩ := down (B+1)
  have s := slow_lead center
  obtain ⟨i,j,t,_,z⟩ := duration s ((height_iff (N:=N+M) (H:=B+1) s (by omega)).mpr
    ⟨⟨a,b,l,by omega,v⟩,⟨c,e,w,by omega,h⟩⟩)
  exact ⟨i,j,by omega,by omega,z⟩

end Ruliology.CellularAutomata.BallotReturns

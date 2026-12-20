module
public import Payment

/-!
# A history that predicts the next centre forever

Read the joint word of length k from a start s: the centres at offsets 0 to k and the
western inputs at offsets 0 to k-1. The word is recurrent when it returns at arbitrarily
late starts. A predictor is a recurrent word all of whose recurrent extensions fix the next
centre at every one of their visits, early visits included.

Bounded families of pairwise heard starts give a predictor extending any recurrent word,
and a centre clock bounds families. So a single recurrent word without a predictor among
its extensions excludes every clock.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Predictor
open Rule30Jen Payment

/-- The starts s and t carry the same joint word of length k. -/
def Agree (k s t : Nat) : Prop :=
  (∀ i ≤ k, C (s+i) = C (t+i)) ∧ ∀ i < k, W (s+i) = W (t+i)

/-- The word of length k read from s returns at arbitrarily late starts. -/
def Rec (s k : Nat) : Prop := ∀ n, ∃ t ≥ n, Agree k s t

/-- Every recurrent extension fixes its next centre across all of its visits. -/
def Predictor (s k : Nat) : Prop :=
  Rec s k ∧ ∀ s' k', k ≤ k' → Agree k s s' → Rec s' k' →
    ∀ t, Agree k' s' t → C (t+k'+1) = C (s'+k'+1)

/-- Every family of pairwise heard starts has at most K members. -/
def Bounded (K : Nat) : Prop :=
  ∀ B P, Family B P → total (fun x => bit (P x)) B ≤ K

/-- No family of more than w members lies inside the visits of the word. -/
def Narrow (w s k : Nat) : Prop :=
  ∀ B P, Family B P → (∀ x, P x → Agree k s x) → total (fun x => bit (P x)) B ≤ w

private theorem agreeRefl (k s : Nat) : Agree k s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem agreeTrans {k s t u : Nat} (a : Agree k s t) (b : Agree k t u) :
    Agree k s u :=
  ⟨fun i l => (a.1 i l).trans (b.1 i l), fun i l => (a.2 i l).trans (b.2 i l)⟩

private theorem agreeMono {k k' s t : Nat} (h : Agree k' s t) (l : k ≤ k') : Agree k s t :=
  ⟨fun i m => h.1 i (by omega), fun i m => h.2 i (by omega)⟩

private theorem one {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]
private theorem zero {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit, h]

private theorem totalCongr {f g : Nat → Nat} {n : Nat} (h : ∀ x < n, f x = g x) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show total f n + f n = total g n + g n
    rw [ih (fun x l => h x (by omega)), h n (by omega)]

private theorem totalAdd (f g : Nat → Nat) (n : Nat) :
    total (fun x => f x + g x) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show total (fun x => f x + g x) n + (f n + g n) = (total f n + f n) + (total g n + g n)
    rw [ih]
    omega

private theorem totalZero {f : Nat → Nat} {n : Nat} (h : ∀ x < n, f x = 0) :
    total f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show total f n + f n = 0
    rw [ih (fun x l => h x (by omega)), h n (by omega)]

private theorem totalOne {t n : Nat} (l : t < n) : total (fun x => bit (x = t)) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    show total (fun x => bit (x = t)) n + bit (n = t) = 1
    by_cases e : n = t
    · subst e
      rw [totalZero (fun x l => zero (by omega)), one rfl]
    · rw [ih (by omega), zero e]

private theorem totalCut {P : Nat → Prop} {B B' : Nat} (l : B ≤ B') :
    total (fun x => bit (P x ∧ x < B)) B' = total (fun x => bit (P x)) B := by
  induction B' with
  | zero =>
    have e : B = 0 := by omega
    subst e
    rfl
  | succ n ih =>
    by_cases e : B ≤ n
    · show total (fun x => bit (P x ∧ x < B)) n + bit (P n ∧ n < B) = _
      rw [ih e, zero (fun h => by have := h.2; omega), Nat.add_zero]
    · have f : B = n+1 := by omega
      subst f
      exact totalCongr fun x l => by
        by_cases q : P x
        · rw [one ⟨q, l⟩, one q]
        · rw [zero (fun h => q h.1), zero q]

private theorem bitOr {A : Prop} {x t : Nat} (h : x = t → ¬A) :
    bit (A ∨ x = t) = bit A + bit (x = t) := by
  by_cases e : x = t
  · rw [one (Or.inr e), zero (h e), one e]
  · by_cases a : A
    · rw [one (Or.inl a), one a, zero e]
    · rw [zero (fun o => o.elim a e), zero a, zero e]

/-- Two visits of one word whose next centres differ are heard. -/
private theorem heard {k s t u : Nat} (a : Agree k s t) (b : Agree k s u)
    (d : C (t+k+1) ≠ C (u+k+1)) : Heard t u := by
  refine ⟨k+1, ?_, fun j l => (a.1 j (by omega)).symm.trans (b.1 j (by omega)),
    fun j l => (a.2 j (by omega)).symm.trans (b.2 j (by omega))⟩
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact d

private theorem leastOf {Q : Nat → Prop} {n : Nat} (q : Q n) :
    ∃ w, Q w ∧ ∀ v < w, ¬Q v := by
  revert q
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q
    by_cases h : ∃ v < n, Q v
    · obtain ⟨v, l, qv⟩ := h
      exact ih v l qv
    · exact ⟨n, q, fun v l qv => h ⟨v, l, qv⟩⟩

/-- Some one-step extension of a recurrent word is recurrent. -/
private theorem grow {s k : Nat} (r : Rec s k) : ∃ s', Agree k s s' ∧ Rec s' (k+1) := by
  apply Classical.byContradiction
  intro no
  have cut (c w : Bool) :
      ∃ n, ∀ t ≥ n, Agree k s t → C (t+k+1) = c → W (t+k) = w → False := by
    by_cases h : ∃ t, Agree k s t ∧ C (t+k+1) = c ∧ W (t+k) = w
    · obtain ⟨t, a, hc, hw⟩ := h
      have late : ∃ n, ∀ x ≥ n, ¬Agree (k+1) t x := by
        apply Classical.byContradiction
        intro q
        apply no
        refine ⟨t, a, fun n => ?_⟩
        apply Classical.byContradiction
        intro z
        exact q ⟨n, fun x l g => z ⟨x, l, g⟩⟩
      obtain ⟨n, hn⟩ := late
      refine ⟨n, fun x l ax xc xw => hn x l ⟨fun i m => ?_, fun i m => ?_⟩⟩
      · by_cases e : i = k+1
        · subst e
          rw [← Nat.add_assoc, ← Nat.add_assoc, hc, xc]
        · exact (a.1 i (by omega)).symm.trans (ax.1 i (by omega))
      · by_cases e : i = k
        · subst e
          rw [hw, xw]
        · exact (a.2 i (by omega)).symm.trans (ax.2 i (by omega))
    · exact ⟨0, fun t _ a hc hw => h ⟨t, a, hc, hw⟩⟩
  obtain ⟨n1, h1⟩ := cut false false
  obtain ⟨n2, h2⟩ := cut false true
  obtain ⟨n3, h3⟩ := cut true false
  obtain ⟨n4, h4⟩ := cut true true
  obtain ⟨t, l, a⟩ := r (n1+n2+n3+n4)
  cases hc : C (t+k+1) <;> cases hw : W (t+k)
  · exact h1 t (by omega) a hc hw
  · exact h2 t (by omega) a hc hw
  · exact h3 t (by omega) a hc hw
  · exact h4 t (by omega) a hc hw

/-- Some value of the centre occurs at arbitrarily late dates. -/
theorem recurrent : ∃ s, Rec s 0 := by
  by_cases h : ∀ n, ∃ t ≥ n, C t = true
  · obtain ⟨s, _, hs⟩ := h 0
    refine ⟨s, fun n => ?_⟩
    obtain ⟨t, l, ht⟩ := h n
    refine ⟨t, l, fun i m => ?_, fun i m => absurd m (Nat.not_lt_zero _)⟩
    have e : i = 0 := by omega
    subst e
    rw [Nat.add_zero, Nat.add_zero, hs, ht]
  · have late : ∃ n, ∀ t ≥ n, C t = false := by
      apply Classical.byContradiction
      intro q
      apply h
      intro n
      apply Classical.byContradiction
      intro z
      refine q ⟨n, fun t l => ?_⟩
      cases e : C t
      · rfl
      · exact absurd ⟨t, l, e⟩ z
    obtain ⟨n, hn⟩ := late
    refine ⟨n, fun m => ⟨n+m, by omega, fun i l => ?_, fun i l => absurd l (Nat.not_lt_zero _)⟩⟩
    have e : i = 0 := by omega
    subst e
    rw [Nat.add_zero, Nat.add_zero, hn n (Nat.le_refl _), hn (n+m) (by omega)]

/-- **Bounded families leave a permanent prediction.** If no family of pairwise heard starts
exceeds K, every recurrent word has a recurrent extension that is a predictor. -/
theorem predictor {K : Nat} (bd : Bounded K) {s k : Nat} (r : Rec s k) :
    ∃ s' k', k ≤ k' ∧ Agree k s s' ∧ Predictor s' k' := by
  obtain ⟨w, ⟨s', k', e, a, r', fit⟩, low⟩ := leastOf (Q := fun w =>
      ∃ s' k', k ≤ k' ∧ Agree k s s' ∧ Rec s' k' ∧ Narrow w s' k')
    ⟨s, k, Nat.le_refl _, agreeRefl _ _, r, fun B P f _ => bd B P f⟩
  refine ⟨s', k', e, a, r', ?_⟩
  intro s'' k'' e' a' r'' t vt
  obtain ⟨s3, a3, r3⟩ := grow r''
  have pos : 1 ≤ w := by
    have z := fit (s'+1) (fun x => x = s')
      (fun x _ y _ l px py => absurd (px.trans py.symm) (by omega))
      (fun x px => px ▸ agreeRefl k' s')
    rw [totalOne (Nat.lt_succ_self _)] at z
    exact z
  have chain : Agree k s s3 :=
    agreeTrans a (agreeTrans (agreeMono a' e) (agreeMono a3 (by omega)))
  have wide : ¬Narrow (w-1) s3 (k''+1) := fun h3 =>
    low (w-1) (by omega) ⟨s3, k''+1, by omega, chain, r3, h3⟩
  have via (y : Nat) (g : Agree (k''+1) s3 y) : Agree k'' s'' y :=
    agreeTrans a3 (agreeMono g (by omega))
  have next (y : Nat) (g : Agree (k''+1) s3 y) : C (y+k''+1) = C (s3+k''+1) := by
    have h := g.1 (k''+1) (Nat.le_refl _)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at h
    exact h.symm
  have all (x : Nat) (vx : Agree k'' s'' x) : C (x+k''+1) = C (s3+k''+1) := by
    apply Classical.byContradiction
    intro d
    have big : ∃ B P, Family B P ∧ (∀ y, P y → Agree (k''+1) s3 y) ∧
        w ≤ total (fun y => bit (P y)) B := by
      apply Classical.byContradiction
      intro no
      apply wide
      intro B P f v
      apply Classical.byContradiction
      intro m
      exact no ⟨B, P, f, v, by omega⟩
    obtain ⟨B, P, f, v, hw⟩ := big
    have out : ¬P x := fun px => d (next x (v x px))
    have fam : Family (B+x+1) (fun y => (P y ∧ y < B) ∨ y = x) := by
      intro b lb c lc bc pb pc
      rcases pb with ⟨pb, mb⟩ | eb <;> rcases pc with ⟨pc, mc⟩ | ec
      · exact f b mb c mc bc pb pc
      · rw [ec]
        exact heard (via b (v b pb)) vx fun q => d ((next b (v b pb)).symm.trans q).symm
      · rw [eb]
        exact heard vx (via c (v c pc)) fun q => d (q.trans (next c (v c pc)))
      · omega
    have inside : ∀ y, ((P y ∧ y < B) ∨ y = x) → Agree k' s' y := by
      intro y py
      rcases py with ⟨py, _⟩ | ey
      · exact agreeTrans a' (agreeMono (via y (v y py)) e')
      · rw [ey]
        exact agreeTrans a' (agreeMono vx e')
    have z := fit (B+x+1) _ fam inside
    rw [totalCongr (fun y _ => bitOr (A := P y ∧ y < B) (t := x)
        (fun ey h => out (ey ▸ h.1))), totalAdd, totalCut (by omega), totalOne (by omega)] at z
    omega
  exact (all t vt).trans (all s'' (agreeRefl _ _)).symm

/-- Same-phase centres agree after the onset of a clock. -/
private theorem sameC {T p v w : Nat} (per : ∀ t ≥ T, C (t+p) = C t)
    (a : T ≤ v) (b : T ≤ w) (e : v%p = w%p) : C v = C w := by
  obtain ⟨k, j, g⟩ := Nat.mod_eq_mod_iff.mp e
  rw [← periodic_mul per k v a, g, periodic_mul per j w b]

/-- A centre clock of period p from T bounds every family by T+2p. -/
theorem clockBounded {T p : Nat} (hp : 0 < p) (per : ∀ v ≥ T, C (v+p) = C v) :
    Bounded (T+2*p) := by
  intro B P f
  apply Classical.byContradiction
  intro big
  obtain ⟨v, w, a, l, ph, _, d⟩ := locate (n := 0) (N := T) hp f
    (by simp only [Nat.zero_add, Nat.pow_one]; omega)
  exact d (sameC per (by omega) (by omega) (phase ph 1))

/-- **One recurrent word suffices.** If no recurrent extension of one recurrent word
predicts, the centre is not eventually periodic. -/
theorem localNoPredictor {s k : Nat} (r : Rec s k)
    (h : ∀ s' k', k ≤ k' → Agree k s s' → ¬Predictor s' k') : ¬EventuallyPeriodic C := by
  rintro ⟨T, p, hp, per⟩
  obtain ⟨s', k', e, a, pr⟩ := predictor (clockBounded hp per) r
  exact h s' k' e a pr

theorem noPredictor (h : ∀ s k, ¬Predictor s k) : ¬EventuallyPeriodic C := by
  obtain ⟨s, r⟩ := recurrent
  exact localNoPredictor r fun s' k' _ _ => h s' k'

/-- Without predictors the families are unbounded, which yields one fixed pair of faces
splitting audibly at every depth, phase test and cutoff. -/
theorem noPredictorFaces (h : ∀ s k, ¬Predictor s k) :
    ∃ r s, out r ≠ out s ∧ Survives true r s := by
  apply width
  intro K
  apply Classical.byContradiction
  intro no
  obtain ⟨s, r⟩ := recurrent
  obtain ⟨s', k', _, _, pr⟩ := predictor (K := K) (fun B P f => by
    apply Classical.byContradiction
    intro m
    exact no ⟨B, P, f, by omega⟩) r
  exact h s' k' pr

/-- Inside a predictor a western change after a recurrent common word is cancelled:
the centre is white and the effective east changes too. -/
theorem predictorCancels {s k s' k' t u : Nat} (pr : Predictor s k) (e : k ≤ k')
    (a : Agree k s s') (r : Rec s' k') (vt : Agree k' s' t) (vu : Agree k' s' u)
    (d : W (t+k') ≠ W (u+k')) : C (t+k') = false ∧ Y (t+k') ≠ Y (u+k') := by
  have c : C (t+k'+1) = C (u+k'+1) := (pr.2 s' k' e a r t vt).trans (pr.2 s' k' e a r u vu).symm
  have cc : C (t+k') = C (u+k') := (vt.1 k' (Nat.le_refl _)).symm.trans (vu.1 k' (Nat.le_refl _))
  have yd : Y (t+k') ≠ Y (u+k') := fun h => d (by
    rw [← output (t+k'), ← output (u+k')] at c
    change (W (t+k') ^^ Y (t+k')) = (W (u+k') ^^ Y (u+k')) at c
    rw [h] at c
    exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b) _ _ _ c)
  refine ⟨?_, yd⟩
  cases z : C (t+k')
  · rfl
  · exfalso
    apply yd
    have z' : C (u+k') = true := cc.symm.trans z
    change (C (t+k') || cell (t+k') 1) = (C (u+k') || cell (u+k') 1)
    rw [z, z']
    rfl

/-- A recurrent word whose visits are pairwise silent is a predictor. -/
theorem silentPredictor {s k : Nat} (r : Rec s k)
    (quiet : ∀ t u, Agree k s t → Agree k s u → t < u → ¬Heard t u) : Predictor s k := by
  refine ⟨r, fun s' k' e a _ t vt => ?_⟩
  apply Classical.byContradiction
  intro d
  have h1 : Agree k s t := agreeTrans a (agreeMono vt e)
  rcases Nat.lt_trichotomy t s' with l | q | g
  · exact quiet t s' h1 a l (heard vt (agreeRefl k' s') d)
  · exact d (by rw [q])
  · exact quiet s' t a h1 g (heard (agreeRefl k' s') vt (Ne.symm d))

/-- If every word of the orbit recurs, the visits of a predictor are pairwise silent. -/
theorem recurrentPredictor (all : ∀ s k, Rec s k) {s k : Nat} (pr : Predictor s k)
    {t u : Nat} (vt : Agree k s t) (vu : Agree k s u) : ¬Heard t u := by
  rintro ⟨i, d, cc, ww⟩
  have big : k < i := by
    apply Nat.lt_of_not_le
    intro l
    exact d ((vt.1 i l).symm.trans (vu.1 i l))
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  have ag : Agree j t u := ⟨fun m l => cc m (by omega), fun m l => ww m (by omega)⟩
  have nu := pr.2 t j (by omega) vt (all t j) u ag
  apply d
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact nu.symm

/-- **The west is slaved to the masked east.** Inside the recurrent horizon of a predictor,
two visits with the same effective eastern inputs carry the same joint word. By left
permutivity the joint word fixes the western half-window, so within that horizon the west
is a function of the masked east. -/
theorem predictorSlaving {s k t u m : Nat} (pr : Predictor s k) (km : k ≤ m)
    (vt : Agree k s t) (vu : Agree k s u) (r : Rec t m)
    (y : ∀ j < m, Y (t+j) = Y (u+j)) : Agree m t u := by
  induction m with
  | zero =>
    have e : k = 0 := by omega
    subst e
    exact agreeTrans (⟨fun i l => (vt.1 i l).symm, fun i l => (vt.2 i l).symm⟩) vu
  | succ m ih =>
    by_cases e : k = m+1
    · subst e
      exact agreeTrans (⟨fun i l => (vt.1 i l).symm, fun i l => (vt.2 i l).symm⟩) vu
    have r' : Rec t m := fun n => by
      obtain ⟨x, l, g⟩ := r n
      exact ⟨x, l, agreeMono g (by omega)⟩
    have g := ih (by omega) r' (fun j l => y j (by omega))
    have c : C (u+m+1) = C (t+m+1) := pr.2 t m (by omega) vt r' u g
    have w : W (t+m) = W (u+m) := by
      have ct := output (t+m)
      have cu := output (u+m)
      change (W (t+m) ^^ Y (t+m)) = C (t+m+1) at ct
      change (W (u+m) ^^ Y (u+m)) = C (u+m+1) at cu
      rw [y m (by omega), ← c] at ct
      rw [← cu] at ct
      exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b) _ _ _ ct
    refine ⟨fun i l => ?_, fun i l => ?_⟩
    · by_cases q : i = m+1
      · subst q
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact c.symm
      · exact g.1 i (by omega)
    · by_cases q : i = m
      · subst q
        exact w
      · exact g.2 i (by omega)

end Ruliology.CellularAutomata.Rule30Branches.Predictor

import Ruliology.CellularAutomata.Rule30Jen

/-! A local backward decoder implies that every thirteen consecutive
columns include one whose 101 indicator is not eventually periodic.
The finite decoder is a hypothesis of this file. -/
namespace PhaseTwo.Pulse
open Ruliology.CellularAutomata.Rule30Jen

def pulse (t : Nat) (i : Int) : Bool :=
  cell t (i-1) && !cell t i && cell t (i+1)

def block : Nat → Nat → Int → Nat
  | 0, _, _ => 0
  | n+1, t, x => (cell t x).toNat + 2 * block n t (x+1)

def word (t : Nat) (x : Int) : Nat := block 15 t x
def norm (w : Nat) : Nat := w % 16384 + 16384 * ((w / 8192 % 2) ||| (w / 16384 % 2))

def labels : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => (if w%8 = 5 then 1 else 0) + 2 * labels n (w/2)

def mask (w : Nat) := labels 13 w

def Decoder (x : Int) : Prop :=
  ∀ a b : Nat, 5 ≤ a → 5 ≤ b →
  (∀ k : Nat, k ≤ 5 → mask (word (a-k) x) = mask (word (b-k) x)) →
  norm (word (a+1) x) = norm (word (b+1) x) → norm (word a x) = norm (word b x)

theorem label_step (n t : Nat) (x : Int) :
    labels (n+1) (block (n+3) t x) =
      (pulse t (x+1)).toNat + 2 * labels n (block (n+2) t (x+1)) := by
  rw [labels, block]
  have drop : ((cell t x).toNat + 2 * block (n+2) t (x+1))/2 = block (n+2) t (x+1) := by
    cases cell t x <;> simp <;> omega
  rw [drop]
  congr 1
  rw [block, block]
  simp only [pulse, Int.add_sub_cancel]
  cases cell t x <;> cases cell t (x+1) <;> cases cell t (x+1+1) <;>
    simp <;> omega

theorem labels_eq (n t u : Nat) (x : Int)
    (h : ∀ i : Int, x+1 ≤ i → i ≤ x+n → pulse t i = pulse u i) :
    labels n (block (n+2) t x) = labels n (block (n+2) u x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [label_step, label_step, h (x+1) (by omega) (by omega),
      ih (x+1) (fun i h₁ h₂ => h i (by omega) (by omega))]

theorem common (x : Int) (n : Nat)
    (h : ∀ i : Int, x+1 ≤ i → i ≤ x+n → EventuallyPeriodic (fun t => pulse t i)) :
    ∃ T P : Nat, 0 < P ∧ ∀ i : Int, x+1 ≤ i → i ≤ x+n →
      ∀ t : Nat, T ≤ t → pulse (t+P) i = pulse t i := by
  induction n with
  | zero => exact ⟨0, 1, by decide, fun i hi hj => by omega⟩
  | succ n ih =>
    obtain ⟨T,P,hP,e⟩ := ih (fun i a b => h i a (by omega))
    obtain ⟨U,Q,hQ,f⟩ := h (x+n+1) (by omega) (by omega)
    refine ⟨max T U, P*Q, Nat.mul_pos hP hQ, ?_⟩
    intro i a b t ht
    by_cases j : i = x+n+1
    · subst i
      exact periodic_mul (f := fun t => pulse t (x+n+1)) (T := U) (P := Q) f P t (by omega)
    · rw [Nat.mul_comm]
      exact periodic_mul (f := fun t => pulse t i) (e i a (by omega)) Q t (by omega)

theorem pair (x : Int) (t u : Nat) (h : norm (word t x) = norm (word u x)) :
    cell t x = cell u x ∧ cell t (x+1) = cell u (x+1) := by
  have low : word t x % 4 = word u x % 4 := by unfold norm at h; omega
  change ((cell t x).toNat + 2*((cell t (x+1)).toNat + 2*block 13 t (x+1+1))) % 4 =
    ((cell u x).toNat + 2*((cell u (x+1)).toNat + 2*block 13 u (x+1+1))) % 4 at low
  cases e : cell t x <;> cases f : cell u x <;>
    cases g : cell t (x+1) <;> cases l : cell u (x+1) <;>
    simp [e, f, g, l] at low <;> first | exact ⟨rfl, rfl⟩ | omega

/-- Beyond any start, one bounded interval excludes all shifts up to M. -/
theorem bounds (x : Int) (N M : Nat) :
    ∃ T : Nat, N ≤ T ∧ ∀ d : Nat, 0 < d → d ≤ M →
      ∃ t : Nat, N ≤ t ∧ t ≤ T ∧ norm (word (t+d) x) ≠ norm (word t x) := by
  induction M with
  | zero => exact ⟨N, Nat.le_refl _, fun d hd h => by omega⟩
  | succ m ih =>
    obtain ⟨T,ht,f⟩ := ih
    have diff : ∃ t : Nat, N ≤ t ∧ norm (word (t+(m+1)) x) ≠ norm (word t x) := by
      apply Classical.byContradiction
      intro no
      have same (t) (e : N ≤ t) : norm (word (t+(m+1)) x) = norm (word t x) :=
        Classical.byContradiction fun ne => no ⟨t, e, ne⟩
      exact not_adjacent x ⟨N,m+1,by omega,fun t e => (pair x _ _ (same t e)).1⟩
        ⟨N,m+1,by omega,fun t e => (pair x _ _ (same t e)).2⟩
    obtain ⟨s,hs,g⟩ := diff
    refine ⟨max s T, by omega, ?_⟩
    intro d hd h
    by_cases z : d = m+1
    · subst d; exact ⟨s,hs,by omega,g⟩
    · obtain ⟨t,e,b,c⟩ := f d hd (by omega)
      exact ⟨t,e,by omega,c⟩

def bits : Nat → Nat → Int → List Bool
  | 0, _, _ => []
  | n+1, t, x => cell t x :: bits n t (x+1)

theorem bits_len (n t : Nat) (x : Int) : (bits n t x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [bits, List.length_cons, ih]

theorem bits_eq (n t u : Nat) (x : Int) (h : bits n t x = bits n u x) :
    block n t x = block n u x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [bits, List.cons.injEq] at h
    rw [block, block, h.1, ih _ h.2]

theorem thirteen (x : Int) (decode : Decoder x) :
    ∃ i : Int, x+1 ≤ i ∧ i ≤ x+13 ∧ ¬EventuallyPeriodic (fun t => pulse t i) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨N,P,hP,e⟩ := common x 13 (fun i a b =>
    Classical.byContradiction fun ne => no ⟨i,a,by omega,ne⟩)
  have shift (k t : Nat) (h : N ≤ t) : mask (word (t+k*P) x) = mask (word t x) :=
    labels_eq 13 _ _ x (fun i a b =>
      periodic_mul (f := fun t => pulse t i) (e i a b) k t h)
  obtain ⟨T,_,contr⟩ := bounds x (N+5) (2^15*P)
  obtain ⟨i,j,lt,le,eq⟩ := pigeonhole 15 (fun k => bits 15 (T+k*P) x)
    (fun _ => bits_len _ _ _)
  let d := (j-i)*P
  have pos : 0 < d := Nat.mul_pos (by omega) hP
  have big : d ≤ 2^15*P := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s,hs,hs',ne⟩ := contr d pos big
  have start : norm (word (T+i*P+d) x) = norm (word (T+i*P) x) := by
    have id : T+i*P+d = T+j*P := by
      unfold d
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right P (Nat.le_of_lt lt)
      omega
    rw [id]
    exact congrArg norm (bits_eq 15 _ _ x eq).symm
  have back (r : Nat) (hr : r ≤ T+i*P) (lo : N+5 ≤ T+i*P-r) :
      norm (word (T+i*P-r+d) x) = norm (word (T+i*P-r) x) := by
    induction r with
    | zero => exact start
    | succ r ih =>
      apply decode _ _ (by omega) (by omega)
      · intro k hk
        rw [show T+i*P-(r+1)+d-k = T+i*P-(r+1)-k+d by omega]
        exact shift (j-i) _ (by omega)
      · rw [show T+i*P-(r+1)+d+1 = T+i*P-r+d by omega,
            show T+i*P-(r+1)+1 = T+i*P-r by omega]
        exact ih (by omega) (by omega)
  apply ne
  have h := back (T+i*P-s) (by omega) (by omega)
  rwa [show T+i*P-(T+i*P-s) = s by omega] at h

#print axioms thirteen
end PhaseTwo.Pulse

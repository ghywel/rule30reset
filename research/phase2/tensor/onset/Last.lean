module
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# First entry and the last unmatched change of two exterior readings

For any lag compare the western neighbour and the pair of consecutive
eastern readings. The centre is omitted. If the two change flags
coincide from A, the centre repeats or reverses at that lag from A.
Every possible period starts at the same earliest date. Under a clock
both exterior readings keep changing at every period lag.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Last
open Rule30Jen Rule30MaskedJen

abbrev C (t : Nat) := cell t 0
abbrev W (t : Nat) := cell t (-1)
abbrev E (t : Nat) := cell t 1
def double (t : Nat) := E t && E (t+1)
def signal (t : Nat) := W t ^^ double t

def Matched (p t : Nat) : Prop := W (t+p) = W t ↔ double (t+p) = double t
def Quiet (T p : Nat) : Prop := ∀ t, T ≤ t → Matched p t
def Clock (T p : Nat) : Prop := ∀ t, T ≤ t → C (t+p) = C t
def First (T p : Nat) : Prop := Quiet T p ∧ ∀ s, T = s+1 → ¬ Matched p s
def Entry (T : Nat) : Prop :=
  (∃ p, 0 < p ∧ Clock T p) ∧ ∀ s, s < T → ∀ q, 0 < q → ¬ Clock s q

private theorem localBit (w c e r : Bool) :
    (w ^^ (e && rule c e r)) = (c ^^ rule w c e) := by
  cases w <;> cases c <;> cases e <;> cases r <;> decide

theorem bit (t : Nat) : signal t = (C t ^^ C (t+1)) :=
  localBit (W t) (C t) (E t) (cell t 2)

private theorem logic (x y a b : Bool) : ((x=y ↔ a=b) ↔ (x ^^ a) = (y ^^ b)) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem match_iff (t p : Nat) : Matched p t ↔ signal (t+p) = signal t :=
  logic _ _ _ _

theorem boundary (t p : Nat) :
    Matched p t ↔ (C (t+p) = C t ↔ C (t+1+p) = C (t+1)) := by
  rw [match_iff,bit,bit,show t+p+1=t+1+p by omega,logic]

theorem quiet {T p : Nat} (h : Clock T p) : Quiet T p :=
  fun t g => (boundary t p).mpr (iff_of_true (h t g) (h _ (by omega)))

theorem mode {T p : Nat} (h : Quiet T p) :
    Clock T p ∨ (∀ t, T ≤ t → C (t+p) ≠ C t) := by
  have eq (t : Nat) (ht : T ≤ t) : C (t+p) = C t ↔ C (T+p) = C T := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc]
      exact ((boundary (T+n) p).mp (h _ (by omega))).symm.trans (ih (by omega))
  by_cases b : C (T+p) = C T
  · exact .inl (fun t g => (eq t g).mpr b)
  exact .inr (fun t g f => b ((eq t g).mp f))

theorem twice {T p : Nat} (h : Quiet T p) : Clock T (2*p) := by
  intro t l
  rw [show t+2*p = t+p+p by omega]
  rcases mode h with yes | no
  · exact (yes _ (by omega)).trans (yes _ l)
  have rev (x y z : Bool) (r : x ≠ y) (s : y ≠ z) : x = z := by
    cases x <;> cases y <;> cases z <;> simp_all
  exact rev _ _ _ (no _ (by omega)) (no t l)

/-- Every eventual lag of the actual centre pulls back to the very
first time from which the exterior comparison at p always passes. -/
theorem pullback {T p A q : Nat} (hp : 0 < p) (h : Quiet T p) (clk : Clock A q) :
    Clock T q := by
  intro t l
  have r : A ≤ A*(2*p) := Nat.le_mul_of_pos_right A (by omega)
  have f := periodic_mul (f:=C) (twice h) A
  rw [← f (t+q) (by omega),show t+q+A*(2*p)=t+A*(2*p)+q by omega,
      clk _ (by omega),f _ l]

theorem first_iff (T : Nat) : Entry T ↔ ∃ p, 0 < p ∧ First T p := by
  constructor
  · rintro ⟨⟨p,hp,h⟩,prior⟩
    refine ⟨p,hp,quiet h,?_⟩
    rintro s rfl eq
    apply prior s (by omega) p hp
    intro t l
    by_cases v : t=s
    · subst t; exact ((boundary s p).mp eq).mpr (h _ (by omega))
    exact h _ (by omega)
  · rintro ⟨p,hp,h,last⟩
    refine ⟨⟨2*p,by omega,twice h⟩,?_⟩
    intro s l q hq early
    have whole := pullback hq (quiet early) (twice h)
    have pull (t : Nat) (ht : s ≤ t) :
        signal (t+p) = signal t := by
      have r : T ≤ T*(2*p) := Nat.le_mul_of_pos_right T (by omega)
      have f := periodic_mul (f:=signal)
        (T:=s) (P:=2*p) (fun i u => (match_iff i _).mp (quiet whole i u)) T
      rw [← f (t+p) (by omega), show t+p+T*(2*p)=t+T*(2*p)+p by omega,
          (match_iff _ p).mp (h (t+T*(2*p)) (by omega)), f t ht]
    exact last (T-1) (by omega) ((match_iff _ p).mpr (pull _ (by omega)))

theorem allLags {T p A q : Nat} (hp : 0 < p) (h : First T p)
    (hq : 0 < q) (clk : Clock A q) : First T q := by
  have x := pullback hp h.1 clk
  refine ⟨quiet x,?_⟩
  rintro s e y
  apply ((first_iff T).mpr ⟨p,hp,h⟩).2 s (by omega) q hq
  intro t g
  by_cases v : t=s
  · subst t; exact ((boundary s q).mp y).mpr (x _ (by omega))
  exact x _ (by omega)

/-- On a repeating tail, the two exterior readings must change
together at least once within every displayed interval. -/
theorem joint {T p a : Nat} (hp : 0 < p) (h : Clock T p) (l : T ≤ a) :
    ∃ t, a ≤ t ∧ t < 2*a+p ∧ W (t+p) ≠ W t ∧ double (t+p) ≠ double t := by
  apply Classical.byContradiction
  intro no
  have same (t : Nat) (u : a ≤ t) (v : t < 2*a+p) : W (t+p) = W t := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨t,u,v,ne,fun eq => ne ((quiet h _ (by omega)).mpr eq)⟩
  apply window_jen (show a < a+p by omega)
  · intro i _
    rw [show a+p+i=a+i+p by omega]
    exact (h _ (by omega)).symm
  · intro i u
    have one : C (a+i+1) = C (a+p+i+1) := by
      rw [show a+p+i+1=a+i+1+p by omega]
      exact (h _ (by omega)).symm
    change (W (a+i) ^^ orCol 0 (a+i)) = (W (a+p+i) ^^ orCol 0 (a+p+i)) at one
    rw [show a+p+i=a+i+p by omega,same _ (by omega) (by omega)] at one
    rw [show a+p+i=a+i+p by omega]
    exact Bool.xor_right_inj.mp one

theorem problem : Rule30Prize.Problem1 ↔
    ∀ p : Nat, 0 < p → ∀ a : Nat, ∃ t ≥ a, ¬ Matched p t := by
  constructor
  · intro h p hp a
    apply Classical.byContradiction
    intro no
    have u : Quiet a p := fun t l => Classical.byContradiction fun bad => no ⟨t,l,bad⟩
    exact h ⟨a,2*p,by omega,twice u⟩
  · rintro h ⟨a,p,hp,g⟩
    obtain ⟨t,l,b⟩ := h p hp a
    exact b (quiet g _ l)

end Ruliology.CellularAutomata.Rule30Last

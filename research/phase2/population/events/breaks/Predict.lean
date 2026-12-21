module
public import WestClock
public import EastClock

/-!
# A predictor for any finite row

Coordinates W=0, C=1, E=2. FirstEmpty counts transitions before
the interruption. Add one for the time of the empty cell itself.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Forecast
open Rule30Jen EastClock

abbrev Row := Int → Bool

def Bounded (r : Row) (n : Nat) : Prop :=
  ∀ i : Int, i < -(n:Int) ∨ n < i → r i = false

def advance (r : Row) (j : Int) := rule (r (j-1)) (r j) (r (j+1))

def firstMiss (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then 0 else firstMiss (fun i => f (i+1)) n + 1

private theorem found {n : Nat} {f : Nat → Bool} (h : ∃ i, i ≤ n ∧ f i = true) :
    f (firstMiss f n) = true ∧ (∀ i, i < firstMiss f n → f i = false) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨i,hi,h⟩ := h
    rw [show i=0 by omega] at h
    exact ⟨h,fun _ u => False.elim (Nat.not_lt_zero _ u)⟩
  | succ n ih =>
    rw [firstMiss]
    split
    · exact ⟨by assumption, fun _ u => False.elim (Nat.not_lt_zero _ u)⟩
    next hf =>
      obtain ⟨i,hi,h⟩ := h
      have t : i ≠ 0 := by intro e; rw [e] at h; exact hf h
      have a := ih (f:=fun j => f (j+1)) ⟨i-1,by omega, by simpa [Nat.sub_add_cancel (show 1≤i by omega)] using h⟩
      refine ⟨a.1,?_⟩
      intro k hk
      cases k with
      | zero => exact Bool.eq_false_iff.mpr hf
      | succ k => exact a.2 k (by omega)

def west (r : Row) (p : Nat) (i : Nat) := r (-(i:Int)-1) != wave ((p:Int)-i-1)
def east (r : Row) (p : Nat) (i : Nat) := r (3+(i:Int)) != wave ((p:Int)+3+i)

def regular (r : Row) (n p : Nat) : Nat × Triple :=
  let d := firstMiss (west r p) (n+2) + 1
  let u := firstMiss (east r p) (n+2) + 1
  guess r p d (time r 2 (p+2) u)

def group (r : Row) : Triple := (r 0,r 1,r 2)

def predict (r : Row) (n : Nat) : Nat × Triple :=
  let a := group r
  let b := group (advance r)
  if a == motif (phase a) then regular r n (phase a)
  else if active a b then
    let z := regular (advance r) (n+1) (phase b)
    (1+z.1,z.2)
  else (0,emptyMask a b)

variable {x : History} {p u n : Nat}

private theorem drive (law : Law x) (pos : 0 < u)
    (pre : ∀ i : Int, 2 ≤ i → i < 2 + u → x 0 i = wave (p+2+(i-2)))
    (miss : x 0 (2+u) ≠ wave (p+2+(u:Int))) :
    Clock x p (time (x 0) 2 (p+2) u) := by
  intro k hk c
  have z (i : Nat) (h : i < k) : x (0+i) (2-1) = wave (p+2+2*(i:Int)-1) := by
    rw [Nat.zero_add,show (p:Int)+2+2*i-1=p+2*i+1 by omega]
    exact c i h
  rw [show (p:Int)+2*k+2=p+2+2*k by omega]
  by_cases e : k = time (x 0) 2 (p+2) u
  · rw [ite_eq_left e]
    subst k
    obtain ⟨a,b,d⟩ := arrival (p:=(p:Int)+2) law pos pre miss z
    rw [Nat.zero_add] at d
    refine ⟨d,fun _ => ?_⟩
    have f := time_pos (x 0) 2 (p+2) pos
    rw [a _ (by omega)] at b
    simp only [wave,decide_eq_false_iff_not] at b
    rw [wave,decide_eq_true_eq]
    omega
  rw [ite_eq_right e]
  refine ⟨?_,fun h => False.elim (e h)⟩
  simpa only [Nat.zero_add] using matches_before (p:=(p:Int)+2) (k:=k) law pos pre miss (by omega) z

private theorem as_wave (k : Nat) : bit k = wave k := by
  simp only [wave,bit,decide_eq_decide]
  omega

theorem regular_ok (law : Law x) (bound : Bounded (x 0) n)
    (a : group (x 0) = motif p) : FirstEmpty x 0 0 (regular (x 0) n p) := by
  simp only [group,motif,Prod.mk.injEq,as_wave] at a
  push_cast at a
  have we : ∃ i, i ≤ n+2 ∧ west (x 0) p i = true := by
    have go (i : Nat) (lo : n ≤ i) (hi : i ≤ n+2) (z : ((p:Int)-i-1)%5<3) :
        ∃ i, i ≤ n+2 ∧ west (x 0) p i = true :=
      ⟨i,hi,by simp [west,bound (-↑i-1) (by omega),wave,z]⟩
    by_cases h : ((p:Int)-n-1)%5<3
    · exact go n (by omega) (by omega) h
    by_cases g : ((p:Int)-(n+1)-1)%5<3
    · exact go (n+1) (by omega) (by omega) (by omega)
    exact go (n+2) (by omega) (by omega) (by omega)
  have ee : ∃ i, i ≤ n+2 ∧ east (x 0) p i = true := by
    have go (i : Nat) (lo : n ≤ i) (hi : i ≤ n+2) (z : ((p:Int)+3+i)%5<3) :
        ∃ i, i ≤ n+2 ∧ east (x 0) p i = true :=
      ⟨i,hi,by simp [east,bound (3+↑i) (by omega),wave,z]⟩
    by_cases h : ((p:Int)+3+n)%5<3
    · exact go n (by omega) (by omega) h
    by_cases g : ((p:Int)+3+(n+1))%5<3
    · exact go (n+1) (by omega) (by omega) (by omega)
    exact go (n+2) (by omega) (by omega) (by omega)
  let l := firstMiss (west (x 0) p) (n+2)
  let r := firstMiss (east (x 0) p) (n+2)
  obtain ⟨wm,wa⟩ := found we
  obtain ⟨em,ea⟩ := found ee
  simp only [west,bne_iff_ne,bne_eq_false_iff_eq] at wm wa
  simp only [east,bne_iff_ne,bne_eq_false_iff_eq] at em ea
  refine combined (B:=time (x 0) 2 (p+2) (r+1)) (d:=l+1) (p:=p) law
    ⟨by omega,?_,?_⟩ (drive law (by omega) ?_ ?_) (time_pos _ _ _ (by omega))
  · intro i lo hi
    by_cases w : i<0
    · have f := wa (-i-1).toNat (by unfold l at lo; omega)
      rw [show -↑(-i-1).toNat - (1:Int) = i by omega,
        show (p:Int)-↑(-i-1).toNat-1=p+i by omega] at f
      exact f
    have : i=0 ∨ i=1 := by omega
    rcases this with h|h <;> rw [h]
    · simpa using a.1
    exact a.2.1
  · rw [show -(↑(l+1:Nat):Int)= -↑l-1 by omega,
      show (p:Int)-↑(l+1:Nat)=p-l-1 by omega]
    exact wm
  · intro i lo hi
    by_cases e : i=2
    · subst i
      simpa [show (p:Int)+1+1=p+2 by omega] using a.2.2
    have f := ea (i-3).toNat (by unfold r at hi; omega)
    rw [show (3:Int)+↑(i-3).toNat = i by omega,show (p:Int)+3+↑(i-3).toNat=p+2+(i-2) by omega] at f
    exact f
  rw [show (2:Int)+↑(r+1:Nat)=3+r by omega,show (p:Int)+2+↑(r+1:Nat)=p+3+r by omega]
  exact em

def shift (x : History) (s : Nat) (j : Int) : History := fun t i => x (s+t) (j+i)

theorem shifted (law : Law x) (s : Nat) (j : Int) : Law (shift x s j) := by
  intro t i
  simp only [shift,←Nat.add_assoc]
  rw [law,Int.add_assoc,show j+i-1=j+(i-1) by omega]

private theorem after (law : Law x) : x 1 = advance (x 0) := funext (law 0)

private theorem warm (law : Law x) (h : ¬group (x 0) == motif (phase (group (x 0))))
    (a : active (group (x 0)) (group (x 1)) = true) :
    group (x 1) = motif (phase (group (x 1))) := by
  have t : ∀ l w c e r : Bool, let u := (w,c,e)
            let v := (rule l w c, rule w c e, rule c e r)
            ¬(u == motif (phase u)) = true → active u v = true → v = motif (phase v) := by
    decide
  rw [after law] at a ⊢
  simp +ground only [group,advance] at a ⊢
  exact t (x 0 (-1)) (x 0 0) (x 0 1) (x 0 2) (x 0 3) h a

private theorem later {z : Nat × Triple} (a : active (group (x 0)) (group (x 1)) = true)
    (v : FirstEmpty (shift x 1 0) 0 0 z) : FirstEmpty x 0 0 (1+z.1,z.2) := by
  have u : FirstEmpty x 1 0 z := by
    simpa only [FirstEmpty,Band,triple,shift,Nat.zero_add,Int.zero_add,←Nat.add_assoc] using v
  refine ⟨?_,u.2.1,by simpa using u.2.2⟩
  intro k hk
  change k < 1 + z.1 at hk
  cases k with
  | zero => exact a
  | succ i =>
    rw [Nat.zero_add,show i+1=1+i by omega]
    exact u.1 i (by omega)

/-- The complete prediction on any row known to vanish outside [-n,n].
The two scans have at most n+3 candidate positions each, plus a
single local update in the exceptional non-periodic launch. -/
theorem predict_ok (law : Law x) (bound : Bounded (x 0) n) :
    FirstEmpty x 0 0 (predict (x 0) n) := by
  unfold predict
  dsimp only
  split
  next h => exact regular_ok law bound (beq_iff_eq.mp h)
  next h =>
    rw [←after law]
    split
    next a =>
      have b : Bounded (x 1) (n+1) := by
        intro i hi
        rw [after law,advance,bound (i-1) (by omega),bound i (by omega),bound (i+1) (by omega)]
        rfl
      have hh : shift x 1 0 0 = x 1 := by funext i; simp [shift]
      apply later a
      rw [←hh]
      apply regular_ok (shifted law 1 0)
      · rwa [hh]
      rw [hh]
      exact warm law h a
    next a =>
      have u : ∀ y z : Triple, ¬active y z = true →
          emptyMask y z ≠ (false,false,false) := by
        have aux : ∀ l c r a b d : Bool, ¬active (l,c,r) (a,b,d) = true →
            emptyMask (l,c,r) (a,b,d) ≠ (false,false,false) := by decide
        intro y z
        exact aux _ _ _ _ _ _
      exact ⟨fun k hk => False.elim (Nat.not_lt_zero k hk), u _ _ a,rfl⟩

private theorem outside (s : Nat) : ∀ i : Int, (s:Int)<i → cell s i = false := by
  induction s with
  | zero =>
    intro i hi
    simp [cell,show i ≠ 0 by omega]
  | succ s ih =>
    intro i hi
    rw [cell,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

/-- A seed row alone names the next interruption among -1, 0, +1.
The returned date is relative to s and counts outgoing transitions. -/
theorem seed_forecast (s : Nat) :
    FirstEmpty (shift cell s (-1)) 0 0 (predict (fun i => cell s (-1+i)) (s+1)) := by
  apply predict_ok (x:=shift cell s (-1)) (shifted law_seed s (-1))
  intro i hi
  simp only [shift,Nat.add_zero]
  rcases hi with h|h
  · exact cell_eq_false_of_lt s _ (by omega)
  exact outside s _ (by omega)

end Ruliology.CellularAutomata.Rule30EventWords.Forecast

import SecondReading
import Ruliology.CellularAutomata.Rule30LightCone

/-! What would happen if the next western boundary bits were free?
    Every finite continuation of the ordinary reading would be possible.
    This is a statement about different initial rows. -/
namespace West
open Ruliology.CellularAutomata Rule30Realization Rule30LightCone Rule30Jen SecondReading

def below (x : Int → Bool) (t : Nat) : Nat → Int
  | 0 => 0
  | j+1 => below x t j + (-2)^j * bit (evol x t ((t : Int) - j))

def digit (x : Int → Bool) (t : Nat) := xor (evol x t 0) (decide (below x t t < 0))

theorem seed_digit (t : Nat) : digit seed t = binaryDigit 0 t := by
  have e (j : Nat) : below seed t j = read t j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [below,ih,evol_seed]; rfl
  unfold digit binaryDigit
  rw [e,evol_seed,Int.sub_zero,Int.toNat_natCast]
  obtain ⟨W,hW⟩ := read_split t t t
  rw [show t+1+t=2*t+1 by omega, Int.sub_self] at hW
  obtain ⟨s,hs,hm⟩ : ∃ s : Int, (s=1 ∨ s= -1) ∧ (-2 : Int)^t = s * 2^t := by
    rcases neg_two_pow t with ⟨h,-⟩|⟨h,-⟩
    · exact ⟨1,Or.inl rfl,by rw [h]; omega⟩
    · exact ⟨-1,Or.inr rfl,by rw [h]; omega⟩
  have hx : X t = read t t + (s * bit (cell t 0) + 2 * W) * 2 ^ t := by
    unfold X; rw [hW,hm,Int.pow_succ (2:Int)]; grind
  have h := read_lt t t
  rw [hx,floor_bit (two_pow_pos t) h.1 h.2 hs (by cases cell t 0 <;> simp [bit])]
  cases cell t 0 <;> by_cases q : read t t < 0 <;> simp [bit,q]

private theorem east {x y : Int → Bool} (t : Nat)
    (h : ∀ q, -(t:Int) < q → y q = x q) :
    ∀ j, j ≤ t → below y t j = below x t j := by
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro hj
    rw [below,below,ih (by omega),evol_window (x:=x) (x':=y) (fun q a _ => h q (by omega))]

theorem fresh {x y : Int → Bool} (t : Nat)
    (h : ∀ q, -(t:Int) < q → y q = x q)
    (f : y (-(t:Int)) = !x (-(t:Int))) : digit y t = !digit x t := by
  have c := evol_flip_leftmost (x:=x) (x':=y) t 0
    (fun q a _ => h q (by omega)) (by simpa using f)
  unfold digit
  rw [east t h t (by omega),c]
  cases evol x t 0 <;> cases decide (below x t t < 0) <;> rfl

theorem earlier {x y : Int → Bool} {t : Nat} (h : ∀ q, -(t:Int) < q → y q = x q)
    (s : Nat) (hs : s < t) : digit y s = digit x s := by
  unfold digit
  rw [east s (x:=x) (y:=y) (fun q a => h q (by omega)) s (by omega),
    evol_window (x:=x) (x':=y) (fun q a _ => h q (by omega))]

/-- Keep every initial bit fixed except −(L+1), …, −(L+d).
    The first L+1 readings stay identical and the next d are arbitrary. -/
theorem extend (L d : Nat) (word : Nat → Bool) :
    ∃ x : Int → Bool, (∀ q, -(L:Int) ≤ q ∨ q < -((L+d:Nat):Int) → x q = seed q) ∧
      (∀ t, t ≤ L → digit x t = binaryDigit 0 t) ∧
      ∀ t, L < t → t ≤ L+d → digit x t = word t := by
  induction d with
  | zero =>
    exact ⟨seed,fun _ _ => rfl,fun t _ => seed_digit t,fun _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨x,a,b,c⟩ := ih
    let t := L+d+1
    let y := fun q : Int => if q = -(t:Int) then !x q else x q
    have e (q : Int) (hq : -(t:Int) < q) : y q = x q := by simp [y,show q ≠ -(t:Int) by omega]
    by_cases hit : digit x t = word t
    · refine ⟨x,fun q hq => a q (by omega),b,?_⟩
      intro s l u
      by_cases h : s=t
      · exact h.symm ▸ hit
      · exact c s l (by unfold t at h; omega)
    · refine ⟨y,?_,fun s hs => (earlier e s (by unfold t; omega)).trans (b s hs),?_⟩
      · intro q hq
        have ne : q ≠ -(t:Int) := by unfold t; omega
        simp only [y,ite_eq_right ne]
        exact a q (by omega)
      · intro s l u
        by_cases h : s=t
        · rw [h,fresh t e (by simp [y])]
          cases i : digit x t <;> cases j : word t <;> simp_all
        · have h' : s ≤ L+d := by unfold t at h; omega
          exact (earlier e s (by unfold t; omega)).trans (c s l h')
end West

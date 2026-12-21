module
public import Ruliology.CellularAutomata.Rule30UniversalLeftSide

/-!
# A radius-ten obstruction on every sufficiently late row

The two inputs are disjoint windows of 21 flip flags in the very same
transition. They lie strictly between black sites of the parent. The two
centres have opposite flags in the following transition. The obstruction
therefore applies even to a new spatially uniform predictor at every tick.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Strip
open Rule30Jen Rule30Realization Rule30FiniteDiagonals Rule30UniversalLeftSide

abbrev Row := Int → Bool

def flag (x : Row) (t : Nat) (i : Int) := xor (evol x t i) (evol x (t+1) i)

def window (x : Row) (t : Nat) (i : Int) (k : Fin 21) :=
  flag x t (i-10+(k.val : Int))

def Interior (x : Row) (t : Nat) (i : Int) : Prop :=
  ∃ a b, a < i-10 ∧ i+10 < b ∧ evol x t a = true ∧ evol x t b = true

def Collision (x : Row) (t : Nat) : Prop :=
  ∃ i j, Interior x t i ∧ Interior x t j ∧ i+20 < j ∧
    window x t i = window x t j ∧ flag x (t+1) i ≠ flag x (t+1) j

/-- Physical sites move one step deeper in the western strip per tick. -/
def code (j t : Nat) := xor (C j t) (C (j+1) (t+1))

/-- First depth of each window. The centre is ten sites farther east. -/
def west (r : Nat) : Nat :=
  [23454,6213,1238,20160,33736,29827,4864,19792,
    46268,2381,8880,9884,22146,5154,6333,20240][r]?.getD 0 - 10

def east (r : Nat) : Nat :=
  [26807,43986,6893,46150,34408,50521,11148,22075,
    49129,10943,14823,20760,22503,14539,6406,28757][r]?.getD 0 - 10

set_option maxHeartbeats 2000000 in
theorem table : ∀ r, r < 16 →
    0 < west r ∧ west r + 20 < east r ∧ east r + 20 < 53181 ∧
    (C 53201 r = true ∨ C 53181 r = true) ∧
    (∀ k, k < 21 → code (west r + k) r = code (east r + k) r) ∧
    code (west r + 11) (r+1) ≠ code (east r + 11) (r+1) := by
  decide +kernel

theorem code_period (j t q : Nat) : code j (t+q*16) = code j t := by
  rw [code,code,C_add_mul,show t+q*16+1=t+1+q*16 by omega,C_add_mul]

theorem certificate (t : Nat) :
    ∃ a b d : Nat, 0 < a ∧ a+20 < b ∧ b+20 < d ∧ d ≤ 53207 ∧ C d t = true ∧
      (∀ k, k < 21 → code (a+k) t = code (b+k) t) ∧ code (a+11) (t+1) ≠ code (b+11) (t+1) := by
  let r := t % 16
  let q := t / 16
  have time : t = r+q*16 := by unfold r q; omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := table r (by unfold r; omega)
  have right : ∃ d, east r + 20 < d ∧ d ≤ 53207 ∧ C d r = true := by
    rcases h4 with u|v
    · exact ⟨53201,by omega,by omega,u⟩
    · exact ⟨53181,h3,by omega,v⟩
  obtain ⟨d,u,v,w⟩ := right
  refine ⟨west r,east r,d,h1,h2,u,v,?_,?_,?_⟩
  · rw [time,C_add_mul]
    exact w
  · intro k hk
    rw [time,code_period,code_period]
    exact h5 k hk
  · rw [show t+1=r+1+q*16 by omega,code_period,code_period]
    exact h6

def Aligned (x : Row) (lo : Int) (s T : Nat) : Prop :=
  ∀ j, j ≤ 53207 → ∀ t, T ≤ t → Ld x lo j (t+s) = C j t

variable {x : Row} {lo : Int} {s T t : Nat}

/-- Take one common starting time for the finite strip. -/
theorem uniform (left : ∀ p, p < lo → x p = false) (first : x lo = true) :
    ∃ s T, Aligned x lo s T := by
  obtain ⟨shift,h⟩ := universal_left_side left first
  have upto (n : Nat) (bound : n ≤ 53207) :
      ∃ T, ∀ j, j ≤ n → ∀ t, T ≤ t → Ld x lo j (t+shift) = C j t := by
    induction n with
    | zero =>
      obtain ⟨T,p⟩ := h 0 (by omega)
      refine ⟨T,fun j hj => ?_⟩
      rw [show j = 0 by omega]
      exact p
    | succ n ih =>
      obtain ⟨a,p⟩ := ih (by omega)
      obtain ⟨b,q⟩ := h (n+1) bound
      refine ⟨max a b,fun j hj t ht => ?_⟩
      by_cases e : j = n+1
      · rw [e]
        exact q t (by omega)
      · exact p j (by omega) t (by omega)
  exact ⟨shift,upto 53207 (by omega)⟩

theorem flag_at (p : Aligned x lo s T) (ht : T ≤ t) {j : Nat} (hj : j+1 ≤ 53207) :
    flag x (t+s) (lo-↑(t+s)+↑j) = code j t := by
  have a := p j (by omega) t ht
  have b := p (j+1) hj (t+1) (by omega)
  unfold Ld at a b
  rw [show t+1+s=t+s+1 by omega,show lo-↑(t+s+1)+↑(j+1)=lo-↑(t+s)+↑j by omega] at b
  rw [flag,code,a,b]

theorem next_at (p : Aligned x lo s T) (ht : T ≤ t) {j : Nat} (hj : j+2 ≤ 53207) :
    flag x (t+s+1) (lo-↑(t+s)+↑j) = code (j+1) (t+1) := by
  have q := flag_at (t := t+1) (j := j+1) p (by omega) (by omega)
  rwa [show t+1+s=t+s+1 by omega,show lo-↑(t+s+1)+↑(j+1)=lo-↑(t+s)+↑j by omega] at q

theorem collision_of_alignment (p : Aligned x lo s T) (ht : T ≤ t) :
    Collision x (t+s) := by
  obtain ⟨a,b,d,wa,ab,bd,hi,black,same,diff⟩ := certificate t
  let base := lo-↑(t+s)
  have l : evol x (t+s) base = true := by
    have q := p 0 (by omega) t ht
    simpa [Ld,C_zero,base] using q
  have r : evol x (t+s) (base+↑d) = true := (p d hi t ht).trans black
  have interior (i : Nat) (il : 0 < i) (ir : i+20 < d) :
      Interior x (t+s) (base+↑(i+10)) :=
    ⟨base,base+↑d,by omega,by omega,l,r⟩
  refine ⟨base+↑(a+10),base+↑(b+10),interior a wa (by omega),interior b (by omega) bd,
    by omega,?_,?_⟩
  · funext k
    have bound := k.isLt
    rw [window,window,show base+↑(a+10)-10+↑k.val=base+↑(a+k.val) by omega,
        show base+↑(b+10)-10+↑k.val=base+↑(b+k.val) by omega]
    exact (flag_at (j := a+k.val) p ht (by omega)).trans
      ((same k.val bound).trans (flag_at (j := b+k.val) p ht (by omega)).symm)
  · change flag x (t+s+1) (lo-↑(t+s)+↑(a+10)) ≠ flag x (t+s+1) (lo-↑(t+s)+↑(b+10))
    rw [next_at p ht (by omega),next_at p ht (by omega)]
    exact diff

theorem eventually_collision (left : ∀ p, p < lo → x p = false) (first : x lo = true) :
    ∃ T, ∀ t, T ≤ t → Collision x t := by
  obtain ⟨s,T,p⟩ := uniform left first
  refine ⟨T+s,fun t ht => ?_⟩
  have q := collision_of_alignment (t := t-s) p (by omega)
  rwa [show t-s+s=t by omega] at q

/-- No spatially uniform radius-ten predictor works on even one whole
late transition. The function may depend on the entire row and date. -/
theorem no_predictor (left : ∀ p, p < lo → x p = false) (first : x lo = true) :
    ∃ T, ∀ t, T ≤ t → ∀ f : (Fin 21 → Bool) → Bool,
      ∃ i, Interior x t i ∧ f (window x t i) ≠ flag x (t+1) i := by
  obtain ⟨T,h⟩ := eventually_collision left first
  refine ⟨T,fun t ht f => ?_⟩
  obtain ⟨i,j,u,v,_,same,diff⟩ := h t ht
  by_cases e : f (window x t i) = flag x (t+1) i
  · rw [same] at e
    exact ⟨j,v,fun q => diff (e.symm.trans q)⟩
  · exact ⟨i,u,e⟩

end Ruliology.CellularAutomata.Rule30Strip

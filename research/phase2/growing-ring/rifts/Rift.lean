import Ruliology.CellularAutomata.Rule30SuperluminalWaves

/-! R554. Cutting the three-cell ring open, including the newly born sites. -/
namespace Rifts
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30SuperluminalWaves
abbrev Row := Int → Bool
def W (i : Int) : Bool := (1244917104 : Nat).testBit (i % 31).toNat

theorem shift (i : Int) : rule (W (i-1)) (W i) (W (i+1)) = W (i+17) := by
  have h : ∀ a : Fin 31, rule (W (a.val-1 : Int)) (W a.val) (W (a.val+1 : Int)) =
      W (a.val+17 : Int) := by decide +kernel
  have z := h ⟨(i%31).toNat,by omega⟩
  simp only [W] at *
  refine Eq.trans ?_ (z.trans ?_) <;> congr 2 <;> omega

theorem walk (c : Int) (t : Nat) (i : Int) :
    evol (fun j => W (j+c)) t i = W (i+c+17*t) := by
  induction t generalizing i with
  | zero => simp [evol]
  | succ t ih =>
    rw [evol,ih,ih,ih,show i-1+c+17*(t:Int)=i+c+17*t-1 by omega,
      show i+1+c+17*(t:Int)=i+c+17*t+1 by omega,shift]
    congr 1; omega

theorem moves (c : Int) : Recurs 2 3 (fun j => W (j+c)) := by
  intro i
  rw [walk]
  unfold W
  congr 2; omega

def code (a : Bool) : Nat := if a then 1 else 0
def five (e : Row) : Nat := code (e 0)+2*code (e 1)+4*code (e 2)+8*code (e 3)+16*code (e 4)
def family (p : Fin 32) (i : Int) := if p.val = 31 then false else W (i+p.val)

set_option maxRecDepth 10000 in
theorem all_waves (x : Row) (h : Recurs 2 3 x) : ∃ p : Fin 32, x = family p := by
  have cover : ∀ a : Fin 32, ∃ p : Fin 32, five (family p) = a.val := by decide +kernel
  have lim : five x < 32 := by unfold five; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide
  obtain ⟨p,hp⟩ := cover ⟨_,lim⟩
  have hy : Recurs 2 3 (family p) := by
    unfold family
    by_cases hh : p.val = 31
    · simp only [ite_eq_left hh]; intro; rfl
    · simp only [ite_eq_right hh]; apply moves
  refine ⟨p, congrArg Subtype.val (window_injective (k := 2) (d := 3) (by decide)
    (a₁ := ⟨x,h⟩) (a₂ := ⟨family p,hy⟩) ?_)⟩
  funext q
  have eq : five (family p) = five x := hp
  have general : ∀ a b c d e f g j r s : Bool,
      code a+2*code b+4*code c+8*code d+16*code e =
      code f+2*code g+4*code j+8*code r+16*code s →
      f=a ∧ g=b ∧ j=c ∧ r=d ∧ s=e := by decide +kernel
  unfold five at eq
  obtain ⟨a,b,c,d,e⟩ := general _ _ _ _ _ _ _ _ _ _ eq
  change x (q.val : Int) = family p (q.val : Int)
  have hq : q.val < 5 := q.isLt
  rcases show (q.val:Int) = 0 ∨ (q.val:Int) = 1 ∨ (q.val:Int) = 2 ∨ (q.val:Int) = 3 ∨
    (q.val:Int) = 4 by omega with i|i|i|i|i <;> rw [i] <;> assumption

abbrev Triple := Fin 8
def a (b : Triple) := b.val.testBit 2
def m (b : Triple) := b.val.testBit 1
def z (b : Triple) := b.val.testBit 0
def L (o : Bool) : Int := if o then 2 else 1
def R (o : Bool) : Int := if o then 1 else 2
def phase (b : Triple) : Int := ([0,8,20,29,11,7,21,22] : List Nat).getD b.val 0
def left (b : Triple) (o : Bool) (i : Int) : Bool :=
  decide (b.val ≠ 0) && W (i + phase b + if o then 16 else 0)
def east (b : Triple) (o : Bool) (i : Int) : Bool :=
  ((if o then [0,13,8,1,11,13,2,1] else [0,2,14,13,4,2,11,13] : List Nat).getD
    b.val 0).testBit ((i-1)%4).toNat
def Fits (b : Triple) (o : Bool) (l r : Int) (x : Row) : Prop :=
  (∀ i, i < l → x i = left b o (i-l)) ∧
  (∀ i, r < i → x i = east b o (i-r)) ∧
  ((b.val = 2 ∨ (b.val = 4 ∧ o = true)) → x r = true)

theorem left_step (b : Triple) (o : Bool) (i : Int) :
    rule (left b o (i-1)) (left b o i) (left b o (i+1)) = left b (!o) (i+L o) := by
  unfold left
  by_cases v : b.val = 0
  · simp [v,rule]
  simp [v]
  generalize phase b = j
  generalize eq : (if o then (16:Int) else 0) = h
  rw [show i-1+j+h=i+j+h-1 by omega,show i+1+j+h=i+j+h+1 by omega,shift]
  cases o <;> simp [W,L] at * <;> congr 2 <;> omega

theorem east_step (b : Triple) (o : Bool) (i : Int) :
    rule (east b o (i-1)) (east b o i) (east b o (i+1)) = east b (!o) (i-R o) := by
  have h : ∀ b : Triple, ∀ o : Bool, ∀ j : Fin 4,
    rule (east b o (j.val-1 : Int)) (east b o j.val) (east b o (j.val+1 : Int)) =
      east b (!o) (j.val-R o : Int) := by decide +kernel
  have v := h b o ⟨(i%4).toNat, by omega⟩
  simp only [east] at *
  refine Eq.trans ?_ (v.trans ?_) <;> congr 2 <;> omega

/-- The three sites on either side needed to take a circular step.
One extra parent beyond either end comes from wraparound. -/
def lp (b : Triple) (o : Bool) (j : Int) :=
  if j = -1 then (if o then m b else a b)
  else if j = -2 then (if o then a b else z b) else z b
def rp (b : Triple) (o : Bool) (j : Int) :=
  if j = 1 then (if o then z b else m b)
  else if j = 2 then (if o then a b else z b) else a b
def pad (b : Triple) (o : Bool) (l r : Int) (x : Row) (i : Int) :=
  if i < l then lp b o (i-l) else if r < i then rp b o (i-r) else x i
def tick (y : Row) (i : Int) := rule (y (i-1)) (y i) (y (i+1))

theorem next_fit {b : Triple} {o : Bool} {l r : Int} {x : Row} (h : Fits b o l r x) :
    Fits b (!o) (l-L o) (r+R o) (tick x) := by
  obtain ⟨w,e,last⟩ := h
  refine ⟨fun i hi => ?_,fun i hi => ?_, fun hb => ?_⟩
  · have : 1 ≤ L o := by cases o <;> decide
    unfold tick
    rw [w _ (by omega), w _ (by omega), w _ (by omega),
      show i-1-l=i-l-1 by omega, show i+1-l=i-l+1 by omega,left_step]
    congr 1; omega
  · have : 1 ≤ R o := by cases o <;> decide
    unfold tick
    rw [e _ (by omega), e _ (by omega), e _ (by omega),
      show i-1-r=i-r-1 by omega, show i+1-r=i-r+1 by omega,east_step]
    congr 1; omega
  · cases o
    · change rule (x (r+2-1)) (x (r+2)) (x (r+2+1)) = true
      rw [e _ (by omega),e _ (by omega),e _ (by omega),
        show r+2-1-r=1 by omega,show r+2-r=2 by omega,show r+2+1-r=3 by omega]
      rcases hb with h|⟨h,_⟩
      · rw [show b = 2 from Fin.ext h]; rfl
      · rw [show b = 4 from Fin.ext h]; rfl
    · simp at hb
      have hv := last (.inl hb)
      change rule (x (r+1-1)) (x (r+1)) (x (r+1+1)) = true
      rw [e (r+1) (by omega),e (r+1+1) (by omega),show r+1-1=r by omega,hv,
        show r+1-r=1 by omega,show r+1+1-r=2 by omega,show b=2 from Fin.ext hb]
      rfl

theorem match_step {b : Triple} {o : Bool} {l r : Int} {x : Row} (h : Fits b o l r x)
    (lr : l ≤ r) (i : Int) (lo : l-L o ≤ i) (hi : i ≤ r+R o) :
    tick x i = tick (pad b o l r x) i := by
  have pr : ∀ (b : Triple) (o : Bool) (c : Bool), ((b.val = 2 ∨ (b.val = 4 ∧ o = true)) → c = true) →
      (c || east b o 1) = (c || rp b o 1) ∧
      rule c (east b o 1) (east b o 2) = rule c (rp b o 1) (rp b o 2) ∧
      (o = false → rule (east b o 1) (east b o 2) (east b o 3) =
        rule (rp b o 1) (rp b o 2) (rp b o 3)) := by decide +kernel
  have pl : ∀ (b : Triple) (o : Bool), left b o (-1) = lp b o (-1) ∧
      left b o (-2) = lp b o (-2) ∧ (o = true → left b o (-3) = lp b o (-3)) := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := pr b o (x r) h.2.2
  have same (j : Int) (jl : l-L o-1 ≤ j) (jr : j ≤ r) : x j = pad b o l r x j := by
    unfold pad
    split
    · rename_i lt
      rw [h.1 _ lt]
      have e := pl b o
      rcases show j-l = -1 ∨ j-l = -2 ∨ (j-l = -3 ∧ o = true) by
        cases o <;> simp [L] at * <;> omega with eq|eq|⟨eq,oo⟩
      · rw [eq]; exact e.1
      · rw [eq]; exact e.2.1
      · rw [eq]; exact e.2.2 oo
    · rw [ite_eq_right (by omega)]
  have right (j : Int) (hj : r < j) : pad b o l r x j = rp b o (j-r) := by
    simp [pad,show ¬j < l by omega,hj]
  unfold tick
  rcases show i < r ∨ i = r ∨ i = r+1 ∨ (i=r+2 ∧ o=false) by
    cases o <;> simp [R] at * <;> omega with lt|eq|eq|⟨eq,oo⟩
  · rw [same _ (by omega) (by omega),same i (by omega) (by omega),same (i+1) (by omega) (by omega)]
  · subst i
    rw [same (r-1) (by omega) (by omega),← same r (by omega) (by omega),
      right (r+1) (by omega),h.2.1 (r+1) (by omega),show r+1-r=1 by omega]
    exact congrArg (xor _) h0
  · subst i
    rw [show r+1-1=r by omega, ← same r (by omega) (by omega),
      right (r+1) (by omega),right (r+1+1) (by omega),h.2.1 (r+1) (by omega),h.2.1 (r+1+1) (by omega),
      show r+1-r=1 by omega,show r+1+1-r=2 by omega]
    exact h1
  · subst i
    rw [right _ (by omega),right _ (by omega),right _ (by omega),
      h.2.1 _ (by omega),h.2.1 _ (by omega),h.2.1 _ (by omega),
      show r+2-1-r=1 by omega,show r+2-r=2 by omega,show r+2+1-r=3 by omega]
    exact h2 oo

/-- Fixed physical coordinates. The starting word occupies 0 through n inclusive. -/
def odd (t : Nat) : Bool := decide (t%2=1)
def lo (t : Nat) : Int := -((3*(t:Int))/2)
def hi (n t : Nat) : Int := n+(3*(t:Int)+1)/2

theorem next_lo (t : Nat) : lo (t+1) = lo t - L (odd t) := by
  simp [lo,L,odd]; split <;> omega
theorem next_hi (n t : Nat) : hi n (t+1) = hi n t + R (odd t) := by
  simp [hi,R,odd]; split <;> omega
theorem next_odd (t : Nat) : odd (t+1) = !(odd t) := by
  apply Bool.eq_iff_iff.mpr; simp [odd]; omega

/-- Only read ring b n seed t on [lo t, hi n t]. -/
def ring (b : Triple) (n : Nat) (seed : Row) : Nat → Row
  | 0 => seed
  | t+1 => tick (pad b (odd t) (lo t) (hi n t) (ring b n seed t))

def fill (b : Triple) (n : Nat) (seed : Row) (i : Int) :=
  if i < 0 then left b false i else if n < i then east b false (i-n) else seed i

theorem inside {b : Triple} {n : Nat} {seed : Row}
    (endbit : b.val = 2 → seed n = true) (t : Nat) :
    Fits b (odd t) (lo t) (hi n t) (evol (fill b n seed) t) ∧
    ∀ i, lo t ≤ i → i ≤ hi n t → ring b n seed t i = evol (fill b n seed) t i := by
  induction t with
  | zero =>
    rw [show hi n 0 = n by simp [hi]]; change Fits b false 0 n (fill b n seed) ∧ ∀ i : Int, 0 ≤ i → i ≤ n → seed i = fill b n seed i
    refine ⟨⟨fun i v => ?_, fun i v => ?_, fun v => ?_⟩, fun i a c => ?_⟩
    · simp [fill,v]
    · simp [fill,v,show ¬i<0 by omega]
    · simp at v
      simp [fill,endbit v]
    · simp [fill,show ¬i<0 by omega,show ¬(n:Int)<i by omega]
  | succ t ih =>
    rw [next_lo,next_hi,next_odd]
    refine ⟨next_fit ih.1,fun i a c => ?_⟩
    have same : pad b (odd t) (lo t) (hi n t) (ring b n seed t) =
        pad b (odd t) (lo t) (hi n t) (evol (fill b n seed) t) := by
      funext j
      unfold pad
      split
      · rfl
      split
      · rfl
      exact ih.2 j (by omega) (by omega)
    rw [ring,same]
    exact (match_step ih.1 (by unfold lo hi; omega) _ a c).symm

end Rifts

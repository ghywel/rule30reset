module
public import Rule30MortalWest
public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30PeriodicRightPreimage
public import Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth
public import Ruliology.CellularAutomata.Rule30InverseSpatialPeriod

/-!
# Spatial periods in the basin of the white row

Every nonconstant row which becomes all white has least spatial period
`3 * 2^k`. Every such period occurs. In fact a row of this period on
its way to all white visits every lower power in order, allowing repeats.

We use Lowry's whole-line period lift, Molina's black image and depth
bounds, Cappallo's inverse on checkerboard-ended targets, and the kit's
compactness theorem. The two possible ancestor spectra for every nonconstant
periodic target can be distinguished by one test on the doubled ring. No assumption on the starting row is needed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ConstantSpectrum

open Rule30Realization (evol)
open Rule30PeriodicPreimageDepth (snapshot snapshot_same)
open Rule30InverseSpatialPeriod (Row Period Nonconstant period_predecessor)
open Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)

def Least (x : Row) (p : Nat) : Prop :=
  0 < p ∧ Period x p ∧ ∀ q, 0 < q → Period x q → p ≤ q

private theorem mixed {x : Row} {p : Nat} (h : Least x p) (hp : 1<p) : Nonconstant x := by
  apply Classical.byContradiction
  intro no
  have one : Period x 1 := by
    intro i
    exact Classical.byContradiction fun g => no ⟨_,_,g⟩
  exact Nat.not_le.mpr hp (h.2.2 _ (by decide) one)

theorem double {x : Row} {p : Nat} (h : Least (evol x 1) p) (hp : 1<p) :
    Least x p ∨ Least x (2*p) := by
  have forward (q : Nat) (hq : Period x q) : Period (evol x 1) q :=
    evol_shift_all hq 1
  by_cases same : Period x p
  · exact Or.inl ⟨h.1,same,fun q z r => h.2.2 q z (forward q r)⟩
  obtain ⟨i,j,diff⟩ := mixed h hp
  have white : ∃ j, evol x 1 j = false := by
    cases a : evol x 1 i with
    | false => exact ⟨i,a⟩
    | true =>
      cases b : evol x 1 j with
      | false => exact ⟨j,b⟩
      | true => exact (diff (a.trans b.symm)).elim
  refine Or.inr ⟨by omega,period_predecessor h.1 h.2.1 white,?_⟩
  intro q z r
  have yq := forward q r
  have ge := h.2.2 q z yq
  have ne : q ≠ p := fun e => same (e ▸ r)
  have gap : Period (evol x 1) (q-p) := by
    intro k
    rw [← h.2.1 (k+↑(q-p:Nat)),show k+↑(q-p:Nat)+p=k+q by omega,yq]
  have := h.2.2 _ (by omega) gap
  omega

private theorem third {x : Row} (h : ∀ i, evol x 1 i = true) : Least x 3 := by
  refine ⟨by decide,fun i => Rule30PeriodicRightPreimage.black_image_period_three
    (b:=i) (fun j _ => h j) i (by omega),?_⟩
  intro q pos per
  by_cases ge : 3≤q
  · exact ge
  have pair (i : Int) : x (i+2) = x i := by
    rcases (show q=1 ∨ q=2 by omega) with e|e
    · subst q; rw [show i+2=i+1+1 by omega]; exact (per (i+1)).trans (per i)
    · subst q; exact per i
  have a := h 1
  have b := h 2
  change (x 0 ^^ (x 1 || x 2)) = true at a
  change (x 1 ^^ (x 2 || x 3)) = true at b
  have pair₀ : x 2 = x 0 := pair 0
  have pair₁ : x 3 = x 1 := pair 1
  rw [pair₀] at a b
  rw [pair₁] at b
  cases u : x 0 <;> cases v : x 1 <;> simp [u,v] at a b

/-- Working back from any row of least period m > 1, every step
preserves or doubles its least period. All intermediate values occur. -/
theorem least_descent {x : Row} {t m : Nat} (hm : 1<m) (h : Least (evol x t) m) :
    ∃ k : Nat, k ≤ t ∧ Least x (m*2^k) ∧
      ∀ j, j ≤ k → ∃ s, s ≤ t ∧ Least (evol x s) (m*2^j) := by
  induction t generalizing x with
  | zero =>
    refine ⟨0,by decide,by simpa [evol] using h,?_⟩
    intro j le
    exact ⟨0,by decide,by simpa [show j=0 by omega] using h⟩
  | succ t ih =>
    have past : Least (evol (evol x 1) t) m := by
      rw [show evol (evol x 1) t = evol x (1+t) from funext (evol_restart x 1 t),
          Nat.add_comm 1]
      exact h
    obtain ⟨k,cap,a,visits⟩ := ih past
    have later (j : Nat) (le : j ≤ k) :
        ∃ s, s ≤ t+1 ∧ Least (evol x s) (m*2^j) := by
      obtain ⟨s,b,c⟩ := visits j le
      refine ⟨1+s,by omega,?_⟩
      rw [←show evol (evol x 1) s = evol x (1+s) from funext (evol_restart x 1 s)]
      exact c
    have big : 1 < m*2^k := Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))
    rcases double a big with same|more
    · exact ⟨k,by omega,same,later⟩
    have raised : Least x (m*2^(k+1)) := by
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
      exact more
    refine ⟨k+1,by omega,raised,?_⟩
    intro j le
    by_cases e : j≤k
    · exact later j e
    rw [show j=k+1 by omega]
    exact ⟨0,by omega,raised⟩

/-! The compactness proof adapts the private onto argument in
Rule30ElementaryFactors, using the checkerboard inverse. -/

private theorem onto (y : Row) : ∃ x, evol x 1 = y := by
  let target (n : Nat) : Row := fun i => if i≤n then y i else Rule30CheckerboardLock.cb i
  let pre (n : Nat) := Rule30CheckerboardLock.pred (target n) n
  have atCut (n : Nat) (i : Int) (hi : i≤n) : evol (pre n) 1 i = y i := by
    have h := Rule30CheckerboardLock.pred_pre (target n) n
      (fun j hj => by simp [target,show ¬j≤n by omega]) i
    exact h.symm.trans (by simp [target,hi])
  let pack := fun (j : Int) => if j < 0 then 2*j.natAbs+1 else 2*j.natAbs
  let loc := fun (n : Nat) => if n%2=0 then (↑(n/2) : Int) else -↑(n/2)
  obtain ⟨bits,lim⟩ := Rule30BinaryLimits.limit_prefix (fun n j => pre n (loc j))
  refine ⟨fun i => bits (pack i),funext fun i => ?_⟩
  obtain ⟨n,hn,h⟩ := lim (pack (i-1)+pack i+pack (i+1)+1) i.toNat
  have eq (j : Int) (hj : pack j < pack (i-1)+pack i+pack (i+1)+1) :
      bits (pack j) = pre n j := by
    rw [←h _ hj,show loc (pack j)=j by unfold pack;split <;> unfold loc <;> split <;> omega]
  rw [← atCut n i (by omega)]
  simp only [evol]
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem ancestors (y : Row) (d : Nat) : ∃ x, evol x d = y := by
  induction d with
  | zero => exact ⟨y,rfl⟩
  | succ d ih =>
    obtain ⟨u,a⟩ := ih
    obtain ⟨z,b⟩ := onto u
    refine ⟨z,?_⟩
    rw [Nat.add_comm d 1,←show evol (evol z 1) d = evol z (1+d) from funext (evol_restart z 1 d),b,a]

/-- If a nonconstant periodic target can be reached via even one row
that never returns to itself, every power of two occurs as a multiplier
of the least spatial period of an ancestor. -/
theorem via_transient {y z : Row} {m u : Nat} (hm : 1<m) (h : Least y m)
    (path : evol z u=y) (off : ∀ n : Nat, 0<n → evol z n ≠ z) (k : Nat) :
    ∃ x : Row, Least x (m*2^k) ∧ ∃ t, evol x t=y := by
  let n := 2^(m*2^k)
  obtain ⟨x,arr⟩ := ancestors z n
  have last : evol x (n+u) = y := by
    funext i;rw [←evol_restart,arr,path]
  obtain ⟨b,_,a,visits⟩ := least_descent (x:=x) (t:=n+u) hm (by rw [last];exact h)
  have enough : k≤b := by
    apply Classical.byContradiction
    intro small
    have le : 2^(m*2^b) ≤ n := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨i,j,lt,fit,hit⟩ := Rule30Jen.pigeonhole (m*2^b) (snapshot x (m*2^b))
      (fun _ => by simp [snapshot])
    have same := snapshot_same a.1 a.2.1 hit
    apply off (j-i) (by omega)
    funext q
    rw [←arr,evol_restart,show n+(j-i)=j+(n-i) by omega,←evol_restart,
      ←same,evol_restart,show i+(n-i)=n by omega]
  obtain ⟨s,le,w⟩ := visits k enough
  refine ⟨evol x s,w,n+u-s,?_⟩
  funext i
  rw [evol_restart,Nat.add_sub_of_le le,last]

/-- The other alternative. If there is no transient ancestor, every
ancestor is on the same temporal cycle and has the target's least period. -/
theorem possibilities {y : Row} {m : Nat} (hm : 1<m) (h : Least y m) :
    (∀ x : Row, ∀ t, evol x t=y → Least x m ∧ ∃ s, evol y s=x) ∨
    (∀ k : Nat, ∃ x : Row, Least x (m*2^k) ∧ ∃ t, evol x t=y) := by
  by_cases b : ∃ z : Row, ∃ u, evol z u=y ∧ ∀ n : Nat, 0<n → evol z n ≠ z
  · obtain ⟨_,_,path,off⟩ := b
    exact Or.inr (via_transient hm h path off)
  left
  intro x t eq
  have v : ∃ n : Nat, 0<n ∧ evol x n=x := by
    apply Classical.byContradiction
    intro no
    exact b ⟨x,t,eq,fun n l e => no ⟨n,l,e⟩⟩
  obtain ⟨n,pos,r⟩ := v
  have cycle (a : Nat) : evol x (a*n)=x := by
    induction a with
    | zero => simp [evol]
    | succ a ih =>
      funext i
      rw [Nat.succ_mul,←evol_restart,ih,r]
  have le : t ≤ t*n := Nat.le_mul_of_pos_right _ pos
  have back : evol y (t*n-t) = x := by
    funext i;rw [←eq,evol_restart,Nat.add_sub_of_le le,cycle]
  refine ⟨⟨h.1,?_,?_⟩,_,back⟩
  · exact back ▸ evol_shift_all h.2.1 (t*n-t)
  intro q u v
  exact h.2.2 q u (eq ▸ evol_shift_all v t)

/-- A single finite search on the 2m-ring distinguishes the two alternatives.
It suffices to find one genuinely doubled ancestor within the ring budget. -/
theorem doubled_test {y : Row} {m : Nat} (hm : 1<m) (h : Least y m) :
    (∀ k : Nat, ∃ x : Row, Least x (m*2^k) ∧ ∃ t, evol x t=y) ↔
      ∃ z : Row, Least z (2*m) ∧ ∃ t, t<2^(2*m) ∧ evol z t=y := by
  constructor
  · intro all
    obtain ⟨x,L,d,g⟩ := all 1
    rw [Nat.pow_one,Nat.mul_comm] at L
    refine ⟨x,L,?_⟩
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases early : d<2^(2*m)
      · exact ⟨d,early,g⟩
      obtain ⟨i,j,lt,fit,hit⟩ := Rule30Jen.pigeonhole (2*m) (snapshot x (2*m))
        (fun _ => by simp [snapshot])
      have same := snapshot_same L.1 L.2.1 hit
      apply ih (i+(d-j)) (by omega)
      funext q
      rw [←evol_restart,same,evol_restart,show j+(d-j)=d by omega,g]
  rintro ⟨z,L,t,_,p⟩
  apply via_transient hm h p
  intro n pos eq
  have cycle (a : Nat) : evol z (a*n)=z := by
    induction a with
    | zero => simp [evol]
    | succ a ih =>
      funext i;rw [Nat.succ_mul,←evol_restart,ih,eq]
  have le : t ≤ t*n := Nat.le_mul_of_pos_right _ pos
  have back : evol y (t*n-t) = z := by
    funext i;rw [←p,evol_restart,Nat.add_sub_of_le le,cycle]
  have small := L.2.2 m h.1 (back ▸ evol_shift_all h.2.1 (t*n-t))
  omega

/-- On the way to all black, the least spatial periods of the nonconstant
rows can only stay put or halve. Every intermediate value occurs. -/
theorem descent (x : Row) (n : Nat) (black : ∀ i, evol x (n+1) i = true) :
    ∃ k : Nat, Least x (3*2^k) ∧
      ∀ j, j ≤ k → ∃ s, s ≤ n ∧ Least (evol x s) (3*2^j) := by
  have last : Least (evol x n) 3 := third (x:=evol x n) black
  obtain ⟨k,_,a,b⟩ := least_descent (by decide : 1<3) last
  exact ⟨k,a,b⟩

/-- No spatial periodicity is assumed. -/
theorem least_of_extinct {x : Row} (mix : Nonconstant x) {t : Nat}
    (white : ∀ i, evol x t i=false) : ∃ k : Nat, Least x (3*2^k) := by
  obtain ⟨i,j,d⟩ := mix
  obtain ⟨n,b⟩ := Rule30Settling.last_black (x:=x) ⟨t,white⟩
    (fun a => d ((a i).trans (a j).symm))
  cases n with
  | zero => exact (d ((b i).trans (b j).symm)).elim
  | succ n =>
    obtain ⟨k,h,_⟩ := descent x n b
    exact ⟨k,h⟩

/-- No finite set of spatial periods covers the extinct rows. In fact
each rung occurs at finite depth. The proof uses the kit's depth bound. -/
theorem every_power (k : Nat) :
    ∃ x : Row, Nonconstant x ∧ Least x (3*2^k) ∧ ∃ t, ∀ i, evol x t i=false := by
  let n := 2^(3*2^k)
  obtain ⟨y,q⟩ := ancestors (fun _ => true) (n+1)
  have black (i : Int) : evol y (n+1) i = true := congrFun q i
  obtain ⟨m,hp,visits⟩ := descent y n black
  have enough : k≤m := by
    have cap := Rule30PeriodicPreimageDepth.depth_cap_global hp.1 hp.2.1 black
    apply Classical.byContradiction
    intro notEnough
    have small : 2^(3*2^m) ≤ n :=
      Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  obtain ⟨s,b,r⟩ := visits k enough
  refine ⟨evol y s,mixed r (by have := Nat.two_pow_pos k;omega),r,n+2-s,?_⟩
  intro i
  rw [evol_restart,show s+(n+2-s)=n+1+1 by omega]
  exact Rule30PeriodicPreimageDepth.black_then_white black 1 (by decide) i

/-- Exactly the least spatial periods of nonconstant rows that reach white. -/
theorem spectrum (p : Nat) :
    (∃ x : Row, Nonconstant x ∧ Least x p ∧ ∃ t, ∀ i, evol x t i=false) ↔
      ∃ k : Nat, p=3*2^k := by
  constructor
  · rintro ⟨x,mix,h,t,white⟩
    obtain ⟨k,z⟩ := least_of_extinct mix white
    exact ⟨k,Nat.le_antisymm (h.2.2 _ z.1 z.2.1) (z.2.2 _ h.1 h.2.1)⟩
  rintro ⟨k,rfl⟩
  exact every_power k

end Ruliology.CellularAutomata.Rule30ConstantSpectrum

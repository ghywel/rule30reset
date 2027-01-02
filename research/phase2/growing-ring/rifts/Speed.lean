import Rift

/-! R554. Bounds on the first difference, with no hypotheses on the eastern side. -/
namespace Rifts
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

def Front (x : Row) (s i : Int) : Prop :=
  (∀ j, j < i → x j = W (j+s)) ∧ x i ≠ W (i+s)

def ix (s : Int) := (s%31).toNat
def west (p : Nat) (b : Bool) : Nat :=
  [0,8,26,26,13,13,0,0,18,18,36,36,0,0,0,0,28,28,0,46,9,9,0,0,38,38,1,1,0,19,30,30,
    0,0,4,35,0,22,0,9,27,27,0,0,32,32,19,19,37,37,0,0,18,18,29,29,0,0,10,10,21,21].getD
    (2*p+code b) 0
def eastCost (p : Nat) : Nat :=
  [26,0,1,4,7,10,13,16,19,22,0,0,0,3,6,9,12,15,18,0,0,0,0,2,5,8,11,14,17,20,23].getD p 0

def Pay (p : Nat) (b : Bool) (k : Nat) (c : Bool) : Prop :=
  let q := (p+16+k)%31
  west p b + 9 ≤ west q c + 13*k ∧ k ≤ 20 ∧
    (q = 21 → p = 21 ∧ k = 15) ∧
    (p ≠ 21 → 3*k + eastCost p ≤ 14 + eastCost q)
instance (p : Nat) (b : Bool) (k : Nat) (c : Bool) : Decidable (Pay p b k c) := by
  unfold Pay; infer_instance

/-- k counts from one site before the old front. Branch only while the output still agrees. -/
private def scan (p : Nat) (b : Bool) : Nat → Nat → Bool → Bool → Bool → Bool
  | 0, _, _, _, _ => false
  | f+1, k, l, c, r =>
    let go := fun u =>
      if rule l c r == W ((p:Int)+16+k) then scan p b f (k+1) c r u
      else decide (Pay p b k (rule c r u))
    if k == 0 then go b else go false && go true

set_option maxRecDepth 10000 in
private theorem checked : ∀ p : Fin 31, ∀ b : Bool,
    scan p.val b 21 0 (W ((p.val:Int)-2)) (W ((p.val:Int)-1)) (!W p.val) = true := by
  decide +kernel

def AtStep (x : Row) (s i : Int) (p : Nat) (b : Bool) : Prop :=
  ∃ k : Nat, Front (tick x) (s+17) (i-1+k) ∧ Pay p b k (tick x (i-1+k+1))

private theorem scan_ok {x : Row} {s i : Int} {p : Nat} (hp : p = ix (i+s)) {b : Bool}
    (hb : b = x (i+1)) (f k : Nat)
    (good : ∀ j, j < i-1+k → tick x j = W (j+(s+17)))
    (h : scan p b f k (x (i-1+k-1)) (x (i-1+k)) (x (i-1+k+1)) = true) :
    AtStep x s i p b := by
  induction f generalizing k with
  | zero => simp [scan] at h
  | succ f ih =>
    rw [scan] at h
    let j := i-1+(k:Int)
    let u := x (j+1+1)
    have t : (if rule (x (j-1)) (x j) (x (j+1)) == W ((p:Int)+16+k)
        then scan p b f (k+1) (x j) (x (j+1)) u
        else decide (Pay p b k (rule (x j) (x (j+1)) u))) = true := by
      by_cases a : k = 0
      · have eq : u = b := by unfold u j; rw [hb]; congr 1; omega
        rw [eq]; rw [ite_eq_left (by simp [a])] at h; exact h
      · rw [ite_eq_right (by simp [a])] at h
        cases e : u
        · exact (Bool.and_eq_true_iff.mp h).1
        · exact (Bool.and_eq_true_iff.mp h).2
    have eq : W ((p:Int)+16+k) = W (j+(s+17)) := by
      unfold ix at hp; unfold j W; congr 2; omega
    rw [eq] at t
    split at t
    · rename_i same; have hs := beq_iff_eq.mp same
      apply ih (k+1)
      · intro v hv
        by_cases lt : v < j
        · exact good v lt
        · rw [show v=j by unfold j at *; omega]; exact hs
      · rw [show i-1+((k+1:Nat):Int)=j+1 by unfold j; omega,show j+1-1=j by omega]
        exact t
    · rename_i diff
      refine ⟨k,⟨good,fun e => diff (beq_iff_eq.mpr e)⟩,?_⟩
      change Pay p b k (tick x (j+1))
      rw [tick,show j+1-1=j by omega]
      exact of_decide_eq_true t

theorem step_ok {x : Row} {s i : Int} (h : Front x s i) :
    AtStep x s i (ix (i+s)) (x (i+1)) := by
  have e : x i = !W (i+s) := by
    have a := h.2; cases f : x i <;> cases g : W (i+s) <;> simp_all
  apply scan_ok rfl rfl 21 0
  · intro j hj
    rw [tick,h.1 _ (by omega),h.1 _ (by omega),h.1 _ (by omega),
      show j-1+s=j+s-1 by omega,show j+1+s=j+s+1 by omega,shift]
    congr 1; omega
  · have a := checked ⟨ix (i+s),by unfold ix; omega⟩ (x (i+1))
    rw [show i-1+((0:Nat):Int)=i-1 by omega, show i-1+1=i by omega,
      e,h.1 (i-1-1) (by omega),h.1 (i-1) (by omega)]
    refine Eq.trans ?_ a
    dsimp only
    congr 1 <;> unfold W ix <;> congr 2 <;> omega

private theorem cost (i : Int) (b : Bool) : west (ix i) b ≤ 46 ∧ eastCost (ix i) ≤ 26 := by
  have c : ∀ p : Fin 31, ∀ b : Bool, west p b ≤ 46 ∧ eastCost p ≤ 26 := by decide +kernel
  exact c ⟨ix i,by unfold ix; omega⟩ b

theorem limits {x : Row} {s i : Int} (h : Front x s i) (t : Nat) :
    ∃ j, Front (evol x t) (s+17*t) j ∧
      13*i + west (ix (i+s)) (x (i+1)) ≤ 13*j+4*t + west (ix (j+(s+17*t))) (evol x t (j+1)) ∧
      j ≤ i+14*t+5 ∧
      (ix (j+(s+17*t)) = 21 → ix (i+s) = 21 ∧ j=i+14*t) ∧
      (ix (i+s) ≠ 21 → 3*(j-i)+eastCost (ix (i+s)) ≤ 11*t+eastCost (ix (j+(s+17*t)))) := by
  induction t with
  | zero =>
    refine ⟨i,?_⟩
    have he : evol x 0 = x := rfl
    simp [he,h]; omega
  | succ t ih =>
    obtain ⟨j,hj,w,e,l,r⟩ := ih
    obtain ⟨k,f,a,b,c,d⟩ := step_ok hj
    have e1 : evol x (t+1) = tick (evol x t) := rfl
    rw [e1, show s+17*((t+1:Nat):Int)=s+17*t+17 by omega]
    have e2 : (ix (j+(s+17*t))+16+k)%31 = ix (j-1+k+(s+17*t+17)) := by
      unfold ix; omega
    rw [e2] at a c d
    refine ⟨j-1+k, f, ?_,?_,?_,?_⟩
    · omega
    · by_cases z : ix (j+(s+17*t)) = 21
      · have := l z; omega
      · have zd := d z
        have zz := (cost (j-1+k+(s+17*t+17)) false).2
        omega
    · intro g
      have := c g
      have := l this.1
      omega
    · intro g
      have := r g
      have := d (fun p => g (l p).1)
      omega

theorem speeds {x : Row} {s i : Int} (h : Front x s i) (t : Nat) :
    ∃ j, Front (evol x t) (s+17*t) j ∧
      13*(i-j) ≤ 4*t+46 ∧ j-i ≤ 14*t+5 ∧
      (ix (j+(s+17*t)) = 21 → ix (i+s) = 21 ∧ j=i+14*t) ∧
      (ix (i+s) ≠ 21 → 3*(j-i) ≤ 11*t+26) := by
  obtain ⟨j,f,w,e,l,r⟩ := limits h t
  obtain ⟨u,v⟩ := cost (j+(s+17*t)) (evol x t (j+1))
  exact ⟨j,f,by omega,by omega,l,by intro g; have := r g; omega⟩

end Rifts

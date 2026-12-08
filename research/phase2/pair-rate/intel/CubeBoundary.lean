import Init

/-! The edge-isoperimetric inequality on binary cubes, in integer form so
the kernel check needs neither real logarithms nor analysis. -/
namespace CubeBoundary

private theorem merge_left (a b : Nat) (h : a≤b) :
    2^(2*a) * a^a * b^b ≤ (a+b)^(a+b) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have square : 4*a*(a+j) ≤ (a+(a+j))^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    rw [Nat.mul_assoc 4 a]
    simp only [Nat.mul_add,Nat.add_mul, Nat.mul_comm j a]
    omega
  have small : a+j ≤ a+(a+j) := by omega
  have both := Nat.mul_le_mul (Nat.pow_le_pow_left square a) (Nat.pow_le_pow_left small j)
  rw [← Nat.pow_mul,← Nat.pow_add] at both
  rw [show a+(a+j)=2*a+j by omega]
  rw [Nat.pow_mul (a:=2), show 2^2=4 by decide, Nat.pow_add (a+j), Nat.mul_pow, Nat.mul_pow] at *
  rw [show a+(a+j)=2*a+j by omega] at both
  simpa only [Nat.mul_assoc] using both

/-- Merging two fibre counts produces at least two bits per minority count
when the resulting log mass is measured in base two. -/
theorem merge (a b : Nat) :
    2^(2*min a b) * a^a * b^b ≤ (a+b)^(a+b) := by
  by_cases h : a≤b
  · simpa [Nat.min_eq_left h] using merge_left a b h
  · have h' : b≤a := by omega
    simpa [Nat.min_eq_right h', Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      using merge_left b a h'

/-- Indicator tree of a subset of the n-dimensional binary cube. -/
inductive Fibre : Nat → Type
  | leaf : Bool → Fibre 0
  | fork {n : Nat} : Fibre n → Fibre n → Fibre (n+1)

namespace Fibre

def mass : {n : Nat} → Fibre n → Nat
  | _,.leaf b => b.toNat
  | _,.fork l r => l.mass + r.mass

def inter : {n : Nat} → Fibre n → Fibre n → Fibre n
  | _,.leaf a,.leaf b => .leaf (a && b)
  | _,.fork l r,.fork s t => .fork (l.inter s) (r.inter t)

theorem mass_inter {n : Nat} (a b : Fibre n) :
    (a.inter b).mass ≤ a.mass ∧ (a.inter b).mass ≤ b.mass := by
  induction a with
  | leaf a => cases b with | leaf b => cases a <;> cases b <;> decide
  | fork l r hl hr =>
    cases b with | fork s t =>
      have := hl s
      have := hr t
      simp only [inter,mass]
      omega

/-- Number of directed single-bit flips internal to this fibre. -/
def edges : {n : Nat} → Fibre n → Nat
  | _,.leaf _ => 0
  | _,.fork l r => l.edges + r.edges + 2*(l.inter r).mass


/-- Sharp binary edge-isoperimetry: if a fibre has m vertices and e
directed internal edges, then e ≤ m log₂ m, here expressed as 2^e ≤ m^m. -/
theorem edge_isoperimetric {n : Nat} (a : Fibre n) : 2^a.edges ≤ a.mass^a.mass := by
  induction a with
  | leaf b => cases b <;> decide
  | fork l r hl hr =>
    have h := mass_inter l r
    have cross : 2*(l.inter r).mass ≤ 2*min l.mass r.mass := by omega
    have prod := Nat.mul_le_mul (Nat.mul_le_mul hl hr)
      (Nat.pow_le_pow_right (by decide : 0<2) cross)
    change 2^(l.edges+r.edges+2*(l.inter r).mass) ≤ (l.mass+r.mass)^(l.mass+r.mass)
    rw [Nat.pow_add 2, Nat.pow_add 2]
    apply Nat.le_trans prod
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using merge l.mass r.mass

end Fibre

def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => total k f + f k

def factors : Nat → (Nat → Nat) → Nat
  | 0,_ => 1
  | k+1,f => factors k f * f k

private theorem total_add (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem total_twice (k : Nat) (f : Nat → Nat) :
    total k (fun i => 2*f i) = 2*(total k f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

private theorem total_delta (k a : Nat) :
    total k (fun i => if a=i then 1 else 0) = if a<k then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total,ih]
    split <;> split <;> split <;> omega

private theorem total_zero (k : Nat) : total k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [total,ih]

/-- A finite-valued observable on a binary cube, splitting the domain
coordinates in a fixed order. The leaf labels are any natural numbers. -/
inductive Table : Nat → Type
  | leaf : Nat → Table 0
  | fork {n : Nat} : Table n → Table n → Table (n+1)

namespace Table

def fibre (i : Nat) : {n : Nat} → Table n → Fibre n
  | _,.leaf j => .leaf (decide (j=i))
  | _,.fork l r => .fork (fibre i l) (fibre i r)

def covered (k : Nat) : {n : Nat} → Table n → Prop
  | _,.leaf j => j<k
  | _,.fork l r => covered k l ∧ covered k r

/-- Number of aligned inputs at which two output tables disagree. -/
def differ : {n : Nat} → Table n → Table n → Nat
  | _,.leaf i,.leaf j => if i=j then 0 else 1
  | _,.fork l r,.fork s t => differ l s + differ r t

/-- Sum, over coordinates, of the number of vertices whose single-bit flip
changes the label. Divide by 2^n to get total influence. -/
def changes : {n : Nat} → Table n → Nat
  | _,.leaf _ => 0
  | _,.fork l r => changes l + changes r + 2*differ l r

private theorem cross_partition {n : Nat} (k : Nat) (a b : Table n) (ha : covered k a) :
    total k (fun i => ((fibre i a).inter (fibre i b)).mass) + differ a b = 2^n := by
  induction a with
  | leaf x =>
    cases b with
    | leaf y =>
      change x<k at ha
      by_cases he : x=y
      · subst y
        have eqf : (fun i => ((fibre i (.leaf x)).inter (fibre i (.leaf x))).mass) =
            (fun i => if x=i then 1 else 0) := by
          funext i; by_cases h : x=i <;> simp [fibre,Fibre.inter,Fibre.mass,h]
        rw [eqf,total_delta,ite_eq_left ha]; simp [differ]
      · have eqf : (fun i => ((fibre i (.leaf x)).inter (fibre i (.leaf y))).mass) =
            (fun _ => 0) := by
          funext i
          by_cases h : x=i
          · subst i; simp [fibre,Fibre.inter,Fibre.mass,Ne.symm he]
          · simp [fibre,Fibre.inter,Fibre.mass,h]
        rw [eqf,total_zero]; simp [differ,he]
  | fork l r hl hr =>
    cases b with | fork s t =>
      have h1 := hl s ha.1
      have h2 := hr t ha.2
      simp only [fibre,Fibre.inter,Fibre.mass,differ,total_add,Nat.pow_succ]
      omega

theorem edge_partition {n : Nat} (k : Nat) (a : Table n) (h : covered k a) :
    total k (fun i => (fibre i a).edges) + changes a = n*2^n := by
  induction a with
  | leaf j =>
    change total k (fun _ => 0) + 0 = 0
    simp [total_zero]
  | @fork n l r hl hr =>
    have h1 := hl h.1
    have h2 := hr h.2
    have h3 := cross_partition k l r h.1
    simp only [fibre,Fibre.edges,changes,total_add,total_twice]
    rw [show (n+1)*2^(n+1) = 2*(n*2^n)+2*(2^n) by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ←Nat.mul_assoc]; omega]
    omega

private theorem fibre_product {n : Nat} (a : Table n) (k : Nat) :
    2^(total k (fun i => (fibre i a).edges)) ≤
    factors k (fun i => (fibre i a).mass^(fibre i a).mass) := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [total,Nat.pow_add,factors]
    exact Nat.mul_le_mul ih (Fibre.edge_isoperimetric (fibre k a))

/-- Uniform-cube Shannon entropy is bounded by total flip influence, exactly
in natural arithmetic. Take log₂ and divide by 2^n on both sides. -/
theorem entropy_influence {n : Nat} (a : Table n) (k : Nat) (h : covered k a) :
    2^(n*2^n) ≤ 2^(changes a) * factors k (fun i => (fibre i a).mass^(fibre i a).mass) := by
  rw [←edge_partition k a h, Nat.add_comm, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (fibre_product a k)

end Table
end CubeBoundary

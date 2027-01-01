module

public import Motion

/-! Initial rows and the first tick of joint repetition. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Hearing

def Pair (x : Space) (c : Int) (S p : Nat) :=
  (∀ t, S ≤ t → x (t+p) c = x t c) ∧ (∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))

def Short (x : Space) :=
  (∃ a : Int, ∃ T : Nat, ∀ t : Nat, T ≤ t → x t (a-t) = true) ∧
  ∃ c S p, 0 < p ∧ p < 36 ∧ Pair x c S p

def frontAt (d δ : Int) (t : Nat) : Int := d+6*t + if t%2=0 then 0 else δ

variable {x : Space} {z d δ c : Int} {S p : Nat}

/-- Carry a cut of phase 14 back through any finite transient. -/
theorem genesis (hx : Full x) (h : Short x) : ∃ z, Copies x z := by
  obtain ⟨⟨a,T,black⟩,c,s,p,hp,lt,e,f⟩ := h
  obtain ⟨_,z,_,u⟩ := full_rigidity hx hp lt e f black
  let b := c-9-6*s
  let r := b-((b+14-z)%28)
  have ph : (r+14)%28=z%28 := by unfold r; omega
  let ok := fun t : Nat => ∀ i, i < r+6*t → x t i = Q (14+(r+6*t)-i)
  have early (n : Nat) (t : Nat) (ht : s ≤ t+n) : ok t := by
    induction n generalizing t with
    | zero =>
      intro i hi
      have v := u (t-s) i (by unfold r b at hi; omega) t (by omega)
      exact v.trans (phase (by omega))
    | succ n ih =>
      have v := (retreat (x := x t) (y := x (t+1)) (hx t) (ih (t+1) (by omega))).1
      rw [show r+6*((t+1:Nat):Int)-6 = r+6*t by omega] at v
      exact v
  exact ⟨z,Front.of_west (c := r-1) hx (fun t i hi =>
    (early s t (by omega) i (by omega)).trans (phase (by omega)))⟩

private theorem on_left (m : Motion x z d δ) (v : δ=0 ∨ δ=3 ∨ δ= -3)
    (cut : c < frontAt d δ S) : Through x z c S := by
  intro i hi t ht
  apply (m t).1
  unfold frontAt at cut
  by_cases e : t=S
  · subst t; omega
  split <;> split at cut <;> omega

private theorem at14 (u : Through x z c S) : Pair x c S 14 := by
  have a (i : Int) (hi : i ≤ c) (t : Nat) (ht : S ≤ t) : x (t+14) i = x t i :=
    (u i hi _ (by omega)).trans ((tile_period z t i).trans (u i hi _ ht).symm)
  exact ⟨a c (by omega),a (c-1) (by omega)⟩

/-- The converse needs no extra hypothesis about the diagonal. -/
theorem short_iff (hx : Full x) : Short x ↔ ∃ z, Copies x z := by
  refine ⟨genesis hx,?_⟩
  rintro ⟨z,h⟩
  obtain ⟨b,u⟩ : ∃ b, Through x z b 0 := by
    rcases h with h|⟨d,δ,v,m⟩
    · exact ⟨z,fun i _ t _ => h t i⟩
    · exact ⟨d-1,on_left m v (by simp [frontAt]; omega)⟩
  refine ⟨⟨z,(z-b).toNat,?_⟩,b,0,14,by decide,by decide,at14 u⟩
  intro t ht
  rw [u _ (by omega) t (by omega),tile_black]

/-- The moving boundary gives the exact onset at each pair, even if an
    arbitrary longer period is proposed. -/
theorem onset (hx : Full x) (m : Motion x z d δ) (v : δ=0 ∨ δ=3 ∨ δ= -3)
    (c : Int) (S : Nat) :
    (∃ p, 0 < p ∧ Pair x c S p) ↔ c < frontAt d δ S := by
  refine ⟨?_,fun cut => ⟨14,by decide,at14 (on_left m v cut)⟩⟩
  rintro ⟨p,hp,e,f⟩
  apply Int.lt_of_not_ge
  intro late
  let i := frontAt d δ S
  have per := left_repeats (c := c) (x := x) (fun t j _ => hx t j) e f (c-i).toNat
  rw [show c-((c-i).toNat:Int)=i by unfold i; omega] at per
  let k := (i-d+4).toNat
  have h := Nat.le_mul_of_pos_right k hp
  have q := mul_period (f := fun t => x t i) per (14*k) S (by omega)
  rw [Nat.mul_assoc] at q
  have b := (m (S+14*(k*p))).1 i (by
    have hk : i-d+4 ≤ (k:Int) := by unfold k; omega
    split <;> omega)
  exact (m S).2 (q.symm.trans (b.trans (phase (by unfold i frontAt; omega))))

/-- Even a periodic spatial tail on the right, starting arbitrarily far away,
    excludes both moving fronts. -/
theorem periodic_right (hx : Full x) (h : Short x) (l : Int) (q : Nat) (hq : 0 < q)
    (repeat0 : ∀ i, l ≤ i → x 0 (i+q) = x 0 i) :
    ∃ z, ∀ t i, x t i = tile z t i := by
  have per (t : Nat) (i : Int) (hi : l+t ≤ i) : x t (i+q) = x t i := by
    induction t generalizing i with
    | zero => exact repeat0 i (by omega)
    | succ t ih =>
      rw [hx,hx,show i+q-1=i-1+q by omega,show i+q+1=i+1+q by omega,
        ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
  have many (t : Nat) (i : Int) (hi : l+t ≤ i) (n : Nat) : x t (i+n*q) = x t i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc,per _ _ (by
        have a : (0:Int) ≤ n*q := Int.mul_nonneg (by omega) (by omega)
        omega),ih]
  obtain ⟨z,hz⟩ := genesis hx h
  refine ⟨z,?_⟩
  rcases hz with all|⟨d,δ,v,m⟩
  · exact all
  let t := (l-d+28*q+3).toNat
  let j := frontAt d δ t
  have ge : l+t ≤ j-28*q := by
    have w : l-d+28*q+3 ≤ (t:Int) := by unfold t; omega
    unfold j frontAt; split <;> omega
  have a := many t (j-28*q) ge 28
  rw [show j-28*q+((28:Nat):Int)*q = j by omega] at a
  exact False.elim ((m t).2 (a.trans (((m t).1 (j-28*q) (by unfold j frontAt; omega)).trans
    (phase (by unfold j frontAt; omega)))))

end Ruliology.CellularAutomata.Rule30ShortPair

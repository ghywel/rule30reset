module
public import FirstError
public import Ruliology.CellularAutomata.Rule30Realization

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival
open Rule30Jen Rule30Realization

/-- Coordinate i is the cell at site +(i+1) at genesis. -/
abbrev East := Nat → Bool

def launch (x : East) (j : Int) : Bool :=
  if 0 < j then x (j.toNat - 1) else cell 0 j

def Hit (x : East) (v : Nat) : Prop :=
  (∀ t ≤ v, evol (launch x) t 0 = cell t 0) ∧
  evol (launch x) (v+1) 0 ≠ cell (v+1) 0

/-- A target can select dates by any property, such as the oriented record
of the actual seed and its phase. -/
def Exit (A : Nat → Prop) (x : East) : Prop := ∃ v, A v ∧ Hit x v

def Share (n : Nat) (x y : East) : Prop := ∀ i < n, x i = y i

private theorem cone {x y : Int → Bool} {n : Nat} (h : ∀ j : Int, j ≤ n → x j = y j)
    (t : Nat) (j : Int) (le : j + t ≤ n) : evol x t j = evol y t j := by
  induction t generalizing j with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [evol, evol, ih (j-1) (by omega), ih j (by omega), ih (j+1) (by omega)]

private theorem same {n : Nat} {x y : East} (p : Share n x y)
    (t : Nat) (le : t ≤ n) : evol (launch x) t 0 = evol (launch y) t 0 := by
  refine cone (n:=n) ?_ t 0 (by omega)
  intro j hj
  unfold launch
  split
  · exact p _ (by omega)
  · rfl

private theorem carry {x y : East} {v : Nat} (h : Hit x v) (p : Share (v+1) x y) :
    Hit y v := by
  exact ⟨fun t ht => (same p t (by omega)).symm.trans (h.1 t ht),
    fun e => h.2 ((same p _ (by omega)).trans e)⟩

theorem hit_iff (v : Nat) : (∃ x, Hit x v) ↔ FirstEastError v cell v := by
  constructor
  · rintro ⟨x,h⟩
    let z : Int → Bool := fun j => if j ≤ (v:Int)+1 then launch x j else cell 0 j
    have e (t : Nat) (ht : t ≤ v+1) : evol z t 0 = evol (launch x) t 0 :=
      cone (n:=v+1) (fun j hj => ite_eq_left (by omega)) t 0 (by omega)
    refine ⟨evol z,fun _ _ => rfl,?_,?_,?_⟩
    · intro j hj
      rw [evol,Nat.sub_self]
      rcases hj with h0|h1
      · simp [z,launch,show ¬0 < j by omega,show j ≤ (v:Int)+1 by omega]
      · simp [z,show ¬j ≤ (v:Int)+1 by omega]
    · intro t ht
      rw [Nat.sub_self,Nat.zero_add,e _ (by omega)]
      exact h.1 t ht
    · rw [e _ (by omega)]
      exact h.2
  · rintro ⟨y,hy,far,ok,bad⟩
    let x : East := fun i => y 0 ((i:Int)+1)
    have e (t : Nat) (j : Int) : evol (launch x) t j = y t j := by
      induction t generalizing j with
      | zero =>
        rw [evol,launch]
        split
        · unfold x
          rw [show (((j.toNat-1:Nat):Int)+1)=j by omega]
        · have a := far j (Or.inl (by omega))
          rw [Nat.sub_self] at a
          exact a.symm
      | succ t ih => rw [evol,hy,ih,ih,ih]
    refine ⟨x,fun t ht => ?_,?_⟩
    · rw [e,ok t ht,Nat.sub_self,Nat.zero_add]
    · rw [e]
      exact bad

private def Live (A : Nat → Prop) (n : Nat) (x : East) :=
  ∀ m, ∃ y v, Share n x y ∧ m ≤ v ∧ A v ∧ Hit y v

private theorem extend {A : Nat → Prop} {n : Nat} {x : East} (l : Live A n x) :
    ∃ y, Share n x y ∧ Live A (n+1) y := by
  let set (b : Bool) : East := fun j => if j = n then b else x j
  have adj (b) : Share n x (set b) := by
    intro i hi
    simp [set,show i ≠ n by omega]
  by_cases h : Live A (n+1) (set false)
  · exact ⟨_,adj _,h⟩
  refine ⟨_,adj true,?_⟩
  intro m
  apply Classical.byContradiction
  intro none
  apply h
  intro k
  obtain ⟨y,v,f,b,a,e⟩ := l (max m k)
  have p : Share (n+1) (set (y n)) y := by
    intro i hi
    by_cases c : i=n
    · simp [c,set]
    · simpa [set,c] using f i (by omega)
  cases q : y n with
  | true =>
    rw [q] at p
    exact False.elim (none ⟨y,v,p,by omega,a,e⟩)
  | false =>
    rw [q] at p
    exact ⟨y,v,p,by omega,a,e⟩

private theorem chain {A : Nat → Prop} (root : Live A 0 (fun _ => false)) :
    ∃ x, ∀ n, Live A n x := by
  let next (n : Nat) (x : { z // Live A n z }) : { z // Live A (n+1) z } :=
    ⟨Classical.choose (extend x.property), (Classical.choose_spec (extend x.property)).2⟩
  let s : (n : Nat) → { z // Live A n z } :=
    Nat.rec (motive:=fun n => { z // Live A n z }) ⟨_,root⟩ next
  refine ⟨fun i => (s (i+1)).val i, ?_⟩
  intro n
  have keep (i : Nat) (hi : i < n) : (s (i+1)).val i = (s n).val i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : i=n
      · subst i
        rfl
      exact (ih (by omega)).trans ((Classical.choose_spec (extend (s n).property)).1 i (by omega))
  intro m
  obtain ⟨y,v,p,e⟩ := (s n).property m
  exact ⟨y,v,fun i hi => (keep i hi).trans (p i hi),e⟩

/-- The entire centre is the actual one, although the eastern launch may differ. -/
def Companion (x : East) : Prop := ∀ t, evol (launch x) t 0 = cell t 0

private theorem companion {A : Nat → Prop} {x : East} (l : ∀ n, Live A n x) :
    Companion x := by
  intro t
  obtain ⟨y,v,p,b,_,h⟩ := l t t
  exact (same p _ (by omega)).trans (h.1 _ b)

def Late (A : Nat → Prop) : Prop := ∀ m, ∃ v ≥ m, A v ∧ FirstEastError v cell v

/-- All scales can be witnessed along ONE exact infinite companion. -/
theorem late_iff_limit (A : Nat → Prop) :
    Late A ↔ ∃ x, Companion x ∧ ∀ n, ∃ y v, Share n x y ∧ A v ∧ Hit y v := by
  constructor
  · intro q
    have root : Live A 0 (fun _ => false) := by
      intro m
      obtain ⟨v,b,a,f⟩ := q m
      obtain ⟨x,h⟩ := (hit_iff v).mpr f
      exact ⟨x,v,fun _ h => by omega,b,a,h⟩
    obtain ⟨x,l⟩ := chain root
    refine ⟨x,companion l,fun n => ?_⟩
    obtain ⟨y,v,p,_,a,f⟩ := l n n
    exact ⟨y,v,p,a,f⟩
  · rintro ⟨x,g,q⟩ m
    obtain ⟨y,v,p,a,f⟩ := q m
    refine ⟨v,?_,a,(hit_iff v).mp ⟨y,f⟩⟩
    apply Classical.byContradiction
    intro h
    exact f.2 ((same p _ (by omega)).symm.trans (g _))

/-- Flip site j+1 of the eastern launch. -/
def flip (x : East) (j : Nat) : East := fun i => if i = j then !x i else x i

private theorem pivot {A : Nat → Prop} {x y : East} {n v : Nat}
    (g : Companion x) (p : Share n x y) (a : A v) (h : Hit y v) :
    ∃ j ≥ n, ∃ z, Share (j+1) x z ∧ (∀ i > v, z i = x i) ∧
      ¬Exit A z ∧ Exit A (flip z j) := by
  classical
  let b (k : Nat) : East := fun i => if k ≤ i ∧ i ≤ v then y i else x i
  have pos : Exit A (b n) := by
    refine ⟨v,a,carry h ?_⟩
    intro i hi
    unfold b
    split
    · rfl
    · exact (p i (by omega)).symm
  have neg : ¬Exit A (b (v+1)) := by
    have eq : b (v+1) = x := by
      funext i
      exact ite_eq_right (by omega)
    rw [eq]
    exact fun ⟨_,_,f⟩ => f.2 (g _)
  have crossing (k : Nat) (bad : ¬Exit A (b k)) (ge : n ≤ k) :
      ∃ j ≥ n, j < k ∧ Exit A (b j) ∧ ¬Exit A (b (j+1)) := by
    induction k with
    | zero =>
      obtain rfl : n=0 := by omega
      exact False.elim (bad pos)
    | succ k ih =>
      by_cases u : n=k+1
      · rw [u] at pos
        exact False.elim (bad pos)
      by_cases e : Exit A (b k)
      · exact ⟨k,by omega,by omega,e,bad⟩
      obtain ⟨j,f,r⟩ := ih e (by omega)
      exact ⟨j,f,by omega,r.2⟩
  have bound : n ≤ v+1 := by
    apply Classical.byContradiction
    intro hq
    exact h.2 ((same p _ (by omega)).symm.trans (g _))
  obtain ⟨j,large,hi,e,f⟩ := crossing (v+1) neg bound
  have off (i : Nat) (ne : i ≠ j) : b j i = b (j+1) i := by
    have iff : (j ≤ i ∧ i ≤ v) ↔ (j+1 ≤ i ∧ i ≤ v) := by omega
    simp only [b,iff]
  have atj : b j j ≠ b (j+1) j := by
    intro eq
    have id : b j = b (j+1) := by
      funext i
      by_cases c : i = j
      · exact c ▸ eq
      exact off i c
    exact f (id ▸ e)
  have fx : flip (b (j+1)) j = b j := by
    funext i
    unfold flip
    split
    · subst i
      exact (by decide : ∀ a c : Bool, a ≠ c → (!c) = a) _ _ atj
    · exact (off i (by omega)).symm
  refine ⟨j,large,b (j+1),?_,?_,f,fx.symm ▸ e⟩
  · intro i le
    exact (ite_eq_right (by omega)).symm
  · intro i lt
    exact ite_eq_right (by omega)

/-- Arbitrarily late target reports are equivalent to arbitrarily distant
one-cell switches for the event of ever exiting at a target date. One
companion works for all distances. Preparation from it is finite and
strictly east of the single switch. -/
theorem late_iff_prepared (A : Nat → Prop) :
    Late A ↔ ∃ x, Companion x ∧ ∀ n, ∃ j ≥ n, ∃ z,
      Share (j+1) x z ∧ (∃ m, ∀ i ≥ m, z i = x i) ∧
      ¬Exit A z ∧ Exit A (flip z j) := by
  constructor
  · intro l
    obtain ⟨x,g,u⟩ := (late_iff_limit A).mp l
    refine ⟨x,g,fun n => ?_⟩
    obtain ⟨y,v,p,a,h⟩ := u n
    obtain ⟨j,k,z,b,d,f,e⟩ := pivot g p a h
    exact ⟨j,k,z,b,⟨v+1,fun i l => d i l⟩,f,e⟩
  · rintro ⟨x,g,u⟩
    apply (late_iff_limit A).mpr
    refine ⟨x,g,fun n => ?_⟩
    obtain ⟨j,k,z,p,_,_,v,a,h⟩ := u n
    refine ⟨_,v,?_,a,h⟩
    intro i hi
    rw [flip,ite_eq_right (by omega)]
    exact p _ (by omega)

/-- Equivalently the event of a target first failure has no finite
prefix deciding it, even as measured by individual pivotal sites. -/
theorem late_iff_pivotal (A : Nat → Prop) :
    Late A ↔ ∀ n, ∃ j ≥ n, ∃ z, ¬Exit A z ∧ Exit A (flip z j) := by
  constructor
  · intro l n
    obtain ⟨_,_,a⟩ := (late_iff_prepared A).mp l
    obtain ⟨j,k,z,_,_,b,c⟩ := a n
    exact ⟨j,k,z,b,c⟩
  · intro q n
    obtain ⟨j,k,z,b,v,a,h⟩ := q n
    refine ⟨v,?_,a,(hit_iff v).mp ⟨_,h⟩⟩
    apply Classical.byContradiction
    intro lt
    refine b ⟨v,a,carry h ?_⟩
    intro i le
    exact ite_eq_right (by omega)

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Arrival

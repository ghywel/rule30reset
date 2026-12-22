module
public import West

/-!
# One right half for the two endings of a travelling band
East index 0 is site +1. The initial five letters BBbBB, followed by
copies of aBbBB, can end with b. The same east also permits replacing
the last Bb by a (the altered drive stops at that a).
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Pulse
open Rule30Jen

abbrev Row := Nat → Bool

def drive (t : Nat) := decide (t=0) || bit (2*t+4)
def step (y : Row) (c : Bool) : Row
  | 0 => rule c (y 0) (y 1)
  | i+1 => rule (y i) (y (i+1)) (y (i+2))

def run (y : Row) : Nat → Row
  | 0 => y
  | t+1 => step (run y t) (drive t)

def good (a b c d e f : Bool) : Bool :=
  !a && !b && d && (!c || e || f)

def Front (y : Row) (t n : Nat) : Prop :=
  (2*t+n)%5 = 1 ∧
  (∀ i, i<n → run y t i = bit (2*t+i)) ∧
  good (run y t n) (run y t (n+1)) (run y t (n+2))
    (run y t (n+3)) (run y t (n+4)) (run y t (n+5)) = true

def tick (a b c d e f g : Bool) :=
  rule (rule (rule a b c) (rule b c d) (rule c d e))
    (rule (rule b c d) (rule c d e) (rule d e f))
    (rule (rule c d e) (rule d e f) (rule e f g))

private theorem transfer : ∀ a b c d e f g h : Bool,
    good a b c d e f = true →
    good (tick true false false true a b c) (tick false false true a b c d)
      (tick false true a b c d e) (tick true a b c d e f)
      (tick a b c d e f g) (tick b c d e f g h) = true := by decide +kernel

private theorem wave (p : Nat) : rule (bit (p+4)) (bit p) (bit (p+1)) = bit (p+2) := by
  have h : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  rcases h with h|h|h|h|h <;> simp [rule,bit,Nat.add_mod p,h]

private theorem at_site (y : Row) (t i : Nat) (ht : 0<t)
    (h : ∀ j, j<i → run y t j = bit (2*t+j)) :
    run y (t+1) i = rule (bit (2*t+i+4)) (run y t i) (run y t (i+1)) := by
  cases i with
  | zero => simp [run,step,drive,Nat.ne_of_gt ht]
  | succ i =>
    rw [run,step,h i (by omega)]
    have e : bit (2*t+i) = bit (2*t+(i+1)+4) := by
      simp only [bit,decide_eq_decide];omega
    rw [e]

private theorem advance {y : Row} {t n m : Nat} (ht : 0<t)
    (h : ∀ i, i<n → run y t i = bit (2*t+i))
    (sz : m ≤ n) (bd : m=n → bit (2*t+(n-1)) = true) :
    ∀ i, i<m → run y (t+1) i = bit (2*(t+1)+i) := by
  intro i hi
  rw [at_site y t i ht (fun j hj => h j (by omega)),h i (by omega),
      show 2*(t+1)+i = 2*t+i+2 by omega, ←wave (2*t+i)]
  by_cases a : i+1<n
  · rw [h _ a, Nat.add_assoc (2*t) i 1]
  have e : bit (2*t+i) = true := by rw [show i=n-1 by omega];exact bd (by omega)
  simp [e, rule]

theorem travel {y : Row} {t m : Nat} (ht : 0<t) (h : Front y t (m+1)) :
    Front y (t+3) m ∧ run y (t+1) 0 = bit (2*(t+1)) ∧
      run y (t+2) 0 = bit (2*(t+2)) := by
  obtain ⟨ph,H,g⟩ := h
  have a : bit (2*t+m) = true := by rw [bit,decide_eq_true_eq];omega
  have b : bit (2*(t+1)+m) = true := by rw [bit,decide_eq_true_eq];omega
  have c : bit (2*(t+2)+m) = false := by rw [bit,decide_eq_false_iff_not];omega
  have d : bit (2*(t+2)+m+4) = false := by rw [bit,decide_eq_false_iff_not];omega
  have J := advance ht H (Nat.le_refl _) (fun _ => a)
  have K := advance (by omega : 0<t+1) J (Nat.le_refl _) (fun _ => b)
  have R := advance (by omega : 0<t+2) K (show m≤m+1 by omega) (by intro;omega)
  refine ⟨⟨by omega,R,?_⟩,J 0 (by omega),K 0 (by omega)⟩
  have z := at_site y (t+2) m (by omega) (fun j hj => K j (by omega))
  rw [d,K m (by omega),c] at z
  have Hm : run y t m = true := (H m (by omega)).trans a
  rw [show t+3=t+2+1 by rfl,z]
  have succ (t i : Nat) : run y (t+1) (i+1) = rule (run y t i) (run y t (i+1)) (run y t (i+2)) := rfl
  have Jm : run y (t+1) m = true := (J m (by omega)).trans b
  have Km : run y (t+2) m = false := (K m (by omega)).trans c
  simp only [succ,Hm,Jm,Km]
  exact transfer _ _ _ _ _ _ (run y t (m+7)) (run y t (m+8)) g

def pad (y : Row) : Row
  | 0 | 1 | 2 | 3 => false
  | 4 => true
  | i+5 => y i

private theorem seam (y : Row) (h : run y 2 0 = false) {t : Nat} (ht : t ≤ 4) :
    ∀ i, run (pad y) t (i+5) = run y t i := by
  induction t with
  | zero => intro; rfl
  | succ t ih =>
    have prev := ih (by omega)
    have J : run (pad y) t 4 = drive t := by
      have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
      rcases this with a|a|a|a <;> subst t
      · rfl
      · rfl
      · rfl
      · change rule true false (run (pad y) 2 (0+5)) = true
        change rule true false (run y 2 0) = true;rw [h];rfl
    intro i
    cases i with
    | zero =>
      change rule (run (pad y) t 4) (run (pad y) t (0+5)) (run (pad y) t (1+5)) = _
      rw [J,prev,prev]; rfl
    | succ i =>
      change rule (run (pad y) t (i+5)) (run (pad y) t (i+1+5)) (run (pad y) t (i+2+5)) = _
      rw [prev,prev,prev];rfl

private theorem pad_prefix (y : Row) (h : run y 2 0 = false) {t : Nat}
    (lo : 2 ≤ t) (hi : t ≤ 4) (i : Nat) (l : i<5) :
    run (pad y) t i = bit (2*t+i) := by
  have e : run (pad y) 2 5 = false := (seam y h (by decide : 2 ≤ 4) 0).trans h
  have j : run (pad y) 3 4 = true := by
    change rule true false (run (pad y) 2 5) = true
    rw [e];rfl
  have a : t=2 ∨ t=3 ∨ t=4 := by omega
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases a with a|a|a <;> rcases b with b|b|b|b|b <;> subst t i <;> try rfl
  · exact j
  · change rule false false (run (pad y) 3 4) = _
    rw [j];rfl
  · change rule false (run (pad y) 3 4) (run (pad y) 3 5) = _
    rw [j];rfl

private theorem pad_front {y : Row} {r n : Nat} (a : 2 ≤ r) (b : r ≤ 4)
    (z : run y 2 0 = false) (h : Front y r n) :
    run (pad y) 2 0 = false ∧ Front (pad y) r (n+5) := by
  obtain ⟨p,pre,g⟩ := h
  refine ⟨rfl,by omega,?_,?_⟩
  · intro i hi
    by_cases l : i<5
    · exact pad_prefix y z a b i l
    obtain ⟨i,rfl⟩ : ∃ j, i=j+5 := ⟨i-5,by omega⟩
    rw [seam y z b,pre i (by omega)]
    simp only [bit,decide_eq_decide];omega
  · have e (i : Nat) : run (pad y) r (n+5+i) = run y r (n+i) := by
      rw [show n+5+i = n+i+5 by omega,seam y z b]
    rw [seam y z b,e,e,e,e,e]
    exact g

def seed : Nat → Row
  | 0 => fun i => decide (i=2)
  | 1 => fun i => decide (i=0 ∨ i=3)
  | 2 => fun i => decide (1≤i ∧ i≤3)
  | 3 => fun i => decide (i=4 ∨ i=7)
  | i+4 => pad (seed (i+1))

private theorem launch (k : Nat) (hk : 0<k) :
    ∃ r n, 2≤r ∧ r≤4 ∧ 5*k=r+3*n ∧ run (seed k) 2 0 = false ∧
    Front (seed k) r (n+1) := by
  match k with
  | 0 => omega
  | 1 =>
    refine ⟨2,1,by decide,by decide,by decide,rfl,rfl,?_,rfl⟩
    intro i h
    have a : i=0 ∨ i=1 := by omega
    rcases a with a|a <;> subst i <;> rfl
  | 2 =>
    refine ⟨4,2,by decide,by decide,by decide,rfl,rfl,?_,rfl⟩
    intro i h
    have a : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases a with a|a|a <;> subst i <;> rfl
  | 3 =>
    refine ⟨3,4,by decide,by decide,by decide,rfl,rfl,?_,rfl⟩
    intro i h
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases a with a|a|a|a|a <;> subst i <;> rfl
  | i+4 =>
    obtain ⟨r,n,a,b,e,z,h⟩ := launch (i+1) (by omega)
    exact ⟨r,n+5,a,b,by omega,pad_front a b z h⟩

private theorem march {y : Row} {r n : Nat} (a : 0<r) (h : Front y r (n+1)) :
    Front y (r+3*n) 1 ∧ ∀ t, r ≤ t → t ≤ r+3*n → run y t 0 = bit (2*t) := by
  induction n generalizing r with
  | zero =>
    refine ⟨h,?_⟩
    intro t l u
    rw [show t=r by omega]; exact h.2.1 0 (by decide)
  | succ n ih =>
    obtain ⟨p,b,c⟩ := travel a h
    obtain ⟨u,v⟩ := ih (by omega) p
    rw [show r+3*(n+1)=r+3+3*n by omega]
    refine ⟨u,?_⟩
    intro t l j
    have z : t=r ∨ t=r+1 ∨ t=r+2 ∨ r+3≤t := by omega
    rcases z with z|z|z|z
    · subst t;exact h.2.1 0 (by omega)
    · subst t;exact b
    · subst t;exact c
    exact v _ z j

def finish (a b c d e f g : Bool) :=
  let z : Row := fun i => [a,b,c,d,e,f,g].getD i false
  let j := step z false
  let k := step j true
  let l := step k false
  let m := step l true
  (k 0, l 0, m 0, step m true 0)

private theorem ending : ∀ b c d e f g, good b c d e f g = true →
    finish true b c d e f g = (false,false,true,false) := by decide +kernel

theorem pulse (k : Nat) :
    (∀ t, t<5*k → drive t=false → run (seed k) t 0 = bit (2*t)) ∧
    (0<k → run (seed k) (5*k) 0 = true) ∧
    run (seed k) (5*k+2) 0 = false ∧ run (seed k) (5*k+3) 0 = false ∧
    run (seed k) (5*k+4) 0 = true ∧ run (seed k) (5*k+5) 0 = false := by
  by_cases hk : k=0
  · subst k
    exact ⟨by intro;omega,by intro;omega,rfl,rfl,rfl,rfl⟩
  obtain ⟨r,n,a,b,e,z,h⟩ := launch k (by omega)
  obtain ⟨p,m⟩ := march (by omega) h
  rw [←e] at p m
  have at0 : run (seed k) (5*k) 0 = true := by
    rw [p.2.1 0 (by decide),bit,decide_eq_true_eq];omega
  refine ⟨?_,fun _ => at0,?_⟩
  · intro t ht g
    by_cases l : r ≤ t
    · exact m _ l (by omega)
    have q : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases q with q|q|q|q <;> subst t <;> first | exact z | contradiction
  have d0 : drive (5*k) = false := by
    simp only [drive,bit,Bool.or_eq_false_iff,decide_eq_false_iff_not];constructor <;> omega
  have d1 : drive (5*k+1) = true := by simp [drive,bit];omega
  have d2 : drive (5*k+2) = false := by simp [drive,bit];omega
  have d3 : drive (5*k+3) = true := by simp [drive,bit];omega
  have d4 : drive (5*k+4) = true := by simp [drive,bit];omega
  have g := ending _ _ _ _ _ _ p.2.2
  have y : (run (seed k) (5*k+2) 0, run (seed k) (5*k+3) 0,
      run (seed k) (5*k+4) 0, run (seed k) (5*k+5) 0) = (false,false,true,false) := by
    simp only [run,d0,d1,d2,d3,d4,step,at0]
    exact g
  simpa only [Prod.mk.injEq] using y

end Ruliology.CellularAutomata.Rule30EventWords.Pulse

import Ruliology.CellularAutomata.Rule30LightCone

/-! Fixed velocities for first differences on periodic Rule 30 backgrounds.
    The finite certificate reads from the first differing cell towards the east. -/
namespace Moving
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30LightCone
abbrev Row := Int → Bool
def step (x : Row) (j : Int) := rule (x (j-1)) (x j) (x (j+1))

inductive Tree
| done (a : Nat)
| ask (l r : Tree)
open Tree

def down (T : Tree) (v : Bool) : Tree :=
  match T with
  | done a => done a
  | ask l r => if v then r else l

def read (x : Row) : Tree → Int → Nat
  | done a, _ => a
  | ask l r, i => if x i then read x r (i+1) else read x l (i+1)

theorem more (x : Row) (T : Tree) (i : Int) :
    read x (down T (x i)) (i+1) = read x T i := by
  cases T <;> cases e : x i <;> simp [down,read,e]

structure Table where
  n : Nat
  word : Nat
  s : Int
  h : Nat
  k : List Nat
  wind : Nat
  push : Nat
  cap : Nat
  trees : List Tree

def phase (A : Table) (p : Int) := (p % A.n).toNat
def W (A : Table) (p : Int) := A.word.testBit (phase A p)
def key (A : Table) (p : Int) := A.trees.getD (phase A p) (done 0)
def label (A : Table) (x : Row) (s i : Int) := read x (key A (i+s)) (i+1)
def Front (A : Table) (x : Row) (s i : Int) : Prop :=
  (∀ j, j < i → x j = W A (j+s)) ∧ x i ≠ W A (i+s)

def Allowed (A : Table) (a b k : Nat) : Prop :=
  a ≤ A.h+A.cap ∧ b ≤ A.h+A.cap ∧
  (a < A.h → b = (a+1)%A.h ∧ k = A.k.getD a 0) ∧
  (A.h ≤ b → A.h ≤ a ∧ A.push + 2 + b ≤ 2*k + a)

instance (A : Table) (a b k : Nat) : Decidable (Allowed A a b k) := by
  unfold Allowed; infer_instance

private def finish (A : Table) (k : Nat) : Nat → Tree → Tree → Bool → Bool → Bool
  | _, done a, done b, _, _ => decide (Allowed A a b k)
  | 0, _, _, _, _ => false
  | t+1, a, b, l, c =>
    let go := fun r => finish A k t (down a r) (down b (rule l c r)) c r
    go false && go true

private theorem finish_ok (A : Table) (k f : Nat) (x : Row) (j : Int) (a b : Tree)
    (h : finish A k f a b (x j) (x (j+1)) = true) :
    Allowed A (read x a (j+2)) (read (step x) b (j+1)) k := by
  induction f generalizing j a b with
  | zero =>
    cases a <;> cases b <;> simp [finish,read] at *
    exact h
  | succ t ih =>
    have go (c d : Tree) (u : ∀ r, finish A k t (down c r)
          (down d (rule (x j) (x (j+1)) r)) (x (j+1)) r = true) :
        Allowed A (read x c (j+2)) (read (step x) d (j+1)) k := by
      rw [← more x c,← more (step x) d]
      rw [show j+2+1=j+1+2 by omega]
      apply ih (j+1)
      rw [show j+2=j+1+1 by omega,step,show j+1-1=j by omega]
      exact u _
    cases a <;> cases b
    · simp [finish] at h; exact h
    all_goals
      apply go
      intro r
      simp only [finish,Bool.and_eq_true_iff] at h
      cases r
      · exact h.1
      · exact h.2

private def seek (A : Table) (p : Int) : Nat → Nat → Tree → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _ => false
  | f+1, k, a, l, c, r =>
    let q := p+A.s-1+k
    if rule l c r == W A q then
      seek A p f (k+1) (down a false) c r false &&
      seek A p f (k+1) (down a true) c r true
    else finish A k 12 a (key A q) c r

def probe (A : Table) (p : Int) : Bool :=
  seek A p 30 0 (key A p) (W A (p-2)) (W A (p-1)) (!W A p)

def Next (A : Table) (x : Row) (s i : Int) : Prop :=
  ∃ k : Nat, Front A (step x) (s+A.s) (i-1+k) ∧
    Allowed A (label A x s i) (label A (step x) (s+A.s) (i-1+k)) k

private theorem seek_ok (A : Table) (x : Row) (s i p : Int)
    (hp : ∀ j : Int, phase A (p+j) = phase A (i+s+j))
    (f k : Nat) (a : Tree)
    (good : ∀ j, j < i-1+k → step x j = W A (j+(s+A.s)))
    (readA : read x a (i-1+k+2) = label A x s i)
    (h : seek A p f k a (x (i-1+k-1)) (x (i-1+k)) (x (i-1+k+1)) = true) :
    Next A x s i := by
  induction f generalizing k a with
  | zero => simp [seek] at h
  | succ f ih =>
    let j := i-1+(k:Int)
    have eq : phase A (p+A.s-1+k) = phase A (j+(s+A.s)) := by
      rw [show p+A.s-1+k=p+(A.s-1+k) by omega,hp]
      congr 1; unfold j; omega
    rw [seek, W, key, eq] at h
    split at h
    · rename_i same
      apply ih (k+1) (down a (x (j+2)))
      · intro v hv
        by_cases lt : v < j
        · exact good v lt
        rw [show v=j by unfold j at *; omega]
        exact beq_iff_eq.mp same
      · rw [show i-1+((k+1:Nat):Int)+2=j+2+1 by unfold j; omega,more]; exact readA
      · rw [show i-1+((k+1:Nat):Int)=j+1 by unfold j; omega,show j+1-1=j by omega,
            show j+1+1=j+2 by omega]
        cases e : x (j+2)
        · exact (Bool.and_eq_true_iff.mp h).1
        · exact (Bool.and_eq_true_iff.mp h).2
    · rename_i diff
      refine ⟨k,⟨good,fun e => diff (beq_iff_eq.mpr e)⟩,?_⟩
      rw [← readA]
      exact finish_ok A k 12 x j a (key A (j+(s+A.s))) h

def travel (A : Table) (r : Nat) : Nat → Int
  | 0 => 0
  | t+1 => travel A r t - 1 + A.k.getD ((r+t)%A.h) 0

def Checked (A : Table) : Prop :=
  0 < A.n ∧ 0 < A.h ∧ 2 < A.push ∧ 0 < A.wind ∧
  (∀ p : Fin A.n, rule (W A (p.val-1 : Int)) (W A p.val) (W A (p.val+1 : Int)) =
                    W A (p.val+A.s) ∧ probe A p.val = true) ∧
  (∀ r : Fin A.h, travel A r.val A.h = -(A.wind : Int))

private theorem ph (A : Table) (h : Checked A) (v : Int) :
    ∃ p : Fin A.n, ∀ j, phase A (p.val+j) = phase A (v+j) := by
  have h0 : 0 < (A.n:Int) := by exact_mod_cast h.1
  have e := Int.emod_nonneg v (by omega : (A.n:Int) ≠ 0)
  refine ⟨⟨(v%A.n).toNat,by have := Int.emod_lt_of_pos v h0; omega⟩,?_⟩
  intro j
  simp only [phase,Int.toNat_of_nonneg e]
  rw [Int.emod_add_emod]

theorem runStep (A : Table) (check : Checked A) {x : Row} {s i : Int} (h : Front A x s i) :
    Next A x s i := by
  obtain ⟨p,hp⟩ := ph A check (i+s)
  have eq : phase A p.val = phase A (i+s) := by simpa using hp 0
  have v : x i = !W A (i+s) := by
    have a := h.2; cases f : x i <;> cases g : W A (i+s) <;> simp_all
  apply seek_ok A x s i p.val hp 30 0 (key A p.val)
  · intro j hj
    rw [step,h.1 _ (by omega),h.1 _ (by omega),h.1 _ (by omega)]
    obtain ⟨u,d⟩ := ph A check (j+s)
    have same := (check.2.2.2.2.1 u).1
    have u0 : phase A u.val = phase A (j+s) := by simpa using d 0
    unfold W at same
    rw [show (u.val:Int)-1=u.val+(-1:Int) by omega,d,u0,d,d] at same
    rw [show j-1+s=j+s+(-1) by omega,show j+1+s=j+s+1 by omega,show j+(s+A.s)=j+s+A.s by omega]
    exact same
  · unfold label key
    rw [eq,show i-1+((0:Nat):Int)+2=i+1 by omega]
  · have ch := (check.2.2.2.2.1 p).2
    unfold probe at ch
    rw [show i-1+((0:Nat):Int)=i-1 by omega, show i-1+1=i by omega,
        v,h.1 (i-1-1) (by omega),h.1 (i-1) (by omega)]
    unfold W at ch ⊢
    rw [show (p.val:Int)-2=p.val+(-2:Int) by omega,show (p.val:Int)-1=p.val+(-1:Int) by omega,
        hp,hp,eq] at ch
    rw [show i-1-1+s=i+s+(-2) by omega, show i-1+s=i+s+(-1) by omega]
    exact ch

theorem untouched (A : Table) (h : Checked A) (s : Int) (t : Nat) (i : Int) :
    evol (fun j => W A (j+s)) t i = W A (i+(s+A.s*t)) := by
  induction t generalizing i with
  | zero => simp [evol]
  | succ t ih =>
    rw [evol,ih,ih,ih]
    let v := i+(s+A.s*t)
    obtain ⟨p,d⟩ := ph A h v
    have same := (h.2.2.2.2.1 p).1
    have u : phase A p.val = phase A v := by simpa using d 0
    unfold W at same
    rw [show (p.val:Int)-1=p.val+(-1:Int) by omega,d,u,d,d] at same
    rw [show i-1+(s+A.s*t)=v+(-1) by unfold v; omega,
        show i+1+(s+A.s*t)=v+1 by unfold v; omega,
        show i+(s+A.s*((t+1:Nat):Int))=v+A.s by unfold v; simp [Int.mul_add,Int.add_assoc]]
    exact same

def On (A : Table) (x : Row) (s i : Int) : Prop :=
  Front A x s i ∧ label A x s i < A.h

/-- Before entry, the first difference must outrun an explicit line. -/
theorem escape (A : Table) (h : Checked A) {x : Row} {s i : Int} (f : Front A x s i) (t : Nat) :
    ∃ j, Front A (evol x t) (s+A.s*t) j ∧
      (A.h ≤ label A (evol x t) (s+A.s*t) j →
        A.h ≤ label A x s i ∧
        A.push*(t:Int) + label A (evol x t) (s+A.s*t) j ≤ 2*(j-i) + label A x s i) := by
  induction t with
  | zero =>
    refine ⟨i,?_⟩
    simp [show evol x 0=x by rfl,f]
  | succ t ih =>
    obtain ⟨j,v,u⟩ := ih
    obtain ⟨k,g,_,_,_,a⟩ := runStep A h v
    rw [show evol x (t+1) = step (evol x t) by rfl,show s+A.s*((t+1:Nat):Int)=s+A.s*t+A.s by
      simp [Int.mul_add,Int.add_assoc]]
    refine ⟨_,g,?_⟩
    intro z
    obtain ⟨b,c⟩ := a z
    obtain ⟨e,r⟩ := u b
    refine ⟨e,?_⟩
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem enter (A : Table) (h : Checked A) {x : Row} {s i : Int} (f : Front A x s i)
    {t : Nat} {v : Int} (bad : evol x t v ≠ W A (v+(s+A.s*t)))
    (test : 2*(v-i) + A.cap < A.push*(t:Int)) :
    ∃ j, On A (evol x t) (s+A.s*t) j := by
  obtain ⟨j,g,a⟩ := escape A h f t
  have lo : j ≤ v := by
    by_cases b : v < j
    · exact False.elim (bad (g.1 v b))
    omega
  obtain ⟨_,_,c,_⟩ := runStep A h f
  refine ⟨j,g,?_⟩
  by_cases z : A.h ≤ label A (evol x t) (s+A.s*t) j
  · have := (a z).2
    omega
  omega

theorem finite_enter (A : Table) (h : Checked A) {x : Row} {s i r : Int}
    (f : Front A x s i) (last : x r ≠ W A (r+s))
    (east : ∀ j, r < j → x j = W A (j+s))
    (t : Nat) (time : 2*(r-i)+A.cap < ((A.push:Int)-2)*t) :
    ∃ j, On A (evol x t) (s+A.s*t) j := by
  have z : x r = !W A (r+s) := by cases e : x r <;> cases g : W A (r+s) <;> simp_all
  have b := evol_flip_leftmost (x' := x) (x := fun j => W A (j+s)) t (r+t)
    (fun j hj _ => east j (by omega)) (by rw [show r+t-t=r by omega]; exact z)
  rw [untouched A h] at b
  apply enter A h f (v := r+t)
  · rw [b]; cases W A _ <;> decide
  rw [Int.sub_mul] at time
  omega

theorem trace (A : Table) (h : Checked A) {x : Row} {s i : Int}
    (f : On A x s i) (t : Nat) :
    let r := label A x s i
    let j := i+travel A r t
    Front A (evol x t) (s+A.s*t) j ∧ label A (evol x t) (s+A.s*t) j = (r+t)%A.h := by
  dsimp only
  induction t with
  | zero =>
    simp [show evol x 0=x by rfl,travel,f.1,Nat.mod_eq_of_lt f.2]
  | succ t ih =>
    obtain ⟨k,g,_,_,a,_⟩ := runStep A h ih.1
    have lt := Nat.mod_lt (label A x s i + t) h.2.1
    obtain ⟨v,u⟩ := a (ih.2.symm ▸ lt)
    rw [ih.2] at v u
    rw [show evol x (t+1) = step (evol x t) by rfl,show s+A.s*((t+1:Nat):Int)=s+A.s*t+A.s by
      simp [Int.mul_add,Int.add_assoc],travel,
      show i+(travel A (label A x s i) t-1+A.k.getD ((label A x s i+t)%A.h) 0)=
        i+travel A (label A x s i) t-1+k by omega]
    rw [v,Nat.mod_add_mod,← Nat.add_assoc]
    exact ⟨g,rfl⟩

theorem revolution (A : Table) (h : Checked A) {x : Row} {s i : Int}
    (f : On A x s i) : On A (evol x A.h) (s+A.s*A.h) (i-A.wind) := by
  obtain ⟨u,v⟩ := trace A h f A.h
  have c : travel A (label A x s i) A.h = -(A.wind:Int) := h.2.2.2.2.2 ⟨_,f.2⟩
  rw [c,← Int.sub_eq_add_neg] at u v
  exact ⟨u,v.symm ▸ Nat.mod_lt _ h.2.1⟩

private theorem iterate (x : Row) (a b : Nat) : evol x (a+b) = evol (evol x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

theorem forever (A : Table) (h : Checked A) {x : Row} {s i : Int} {t : Nat}
    (f : On A (evol x t) (s+A.s*t) i) (b : Nat) :
    On A (evol x (t+A.h*b)) (s+A.s*((t+A.h*b:Nat):Int)) (i-A.wind*(b:Int)) := by
  induction b with
  | zero => simpa using f
  | succ b ih =>
    have a := revolution A h ih
    rw [Nat.mul_succ,← Nat.add_assoc,iterate x (t+A.h*b)]
    rw [show i-A.wind*((b+1:Nat):Int)=i-A.wind*(b:Int)-A.wind by
      simp only [Int.natCast_succ,Int.mul_add,Int.mul_one]; omega,
      show s+A.s*((t+A.h*b+A.h:Nat):Int)=s+A.s*((t+A.h*b:Nat):Int)+A.s*A.h by
        simp only [Int.natCast_add, Int.mul_add, Int.add_assoc]]
    exact a

end Moving

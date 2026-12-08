import Ruliology.CellularAutomata.Rule30Realization

/-! A finite strip with its eastern wall prescribed is a reversible transducer
from (western word, initial interior) to (adjacent western word, final
interior). The reversal uses only Rule 30 being permutive in its left input. -/
namespace PairRateChannel
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)

def Bits : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

/-- Space is ordered from the site next to the eastern wall to the west. -/
def push (b : Bool) : (k : Nat) → Bool × Bits k → Bool × Bits k
  | 0, (v,()) => (v,())
  | k+1, (v,(h,z)) =>
    let (l,next) := push h k (v,z)
    (h,(rule l h b,next))

def pull (b : Bool) : (k : Nat) → Bool × Bits k → Bool × Bits k
  | 0, (w,()) => (w,())
  | k+1, (w,(p,z)) =>
    let (v,prev) := pull w k (rule p w b,z)
    (v,(w,prev))

theorem one_inverse (b : Bool) (k : Nat) (a : Bool × Bits k) :
    pull b k (push b k a) = a ∧ push b k (pull b k a) = a := by
  induction k generalizing b with
  | zero => rcases a with ⟨_,⟨⟩⟩; exact ⟨rfl,rfl⟩
  | succ k ih =>
    rcases a with ⟨v,h,z⟩
    constructor
    · obtain ⟨l,next,eq⟩ : ∃ l next, push h k (v,z) = (l,next) :=
        ⟨_,_,rfl⟩
      have inv := (ih h (v,z)).1
      rw [eq] at inv
      have cancel : rule (rule l h b) h b = l := by cases l <;> cases h <;> cases b <;> rfl
      simp only [push,eq,pull,cancel,inv]
    · obtain ⟨u,prev,eq⟩ : ∃ u prev, pull v k (rule h v b,z) = (u,prev) :=
        ⟨_,_,rfl⟩
      have inv := (ih v (rule h v b,z)).2
      rw [eq] at inv
      have cancel : rule (rule h v b) v b = h := by cases h <;> cases v <;> cases b <;> rfl
      simp only [pull,eq,push,inv,cancel]

/-- Time words are ordered earliest first. -/
def scan (k : Nat) : (n : Nat) → Bits n → Bits n × Bits k → Bits n × Bits k
  | 0, (), ((),z) => ((),z)
  | n+1, (b,bs), ((v,vs),z) =>
    let (w,z') := push b k (v,z)
    let (ws,q) := scan k n bs (vs,z')
    ((w,ws),q)

def unscan (k : Nat) : (n : Nat) → Bits n → Bits n × Bits k → Bits n × Bits k
  | 0, (), ((),q) => ((),q)
  | n+1, (b,bs), ((w,ws),q) =>
    let (vs,z') := unscan k n bs (ws,q)
    let (v,z) := pull b k (w,z')
    ((v,vs),z)

theorem block_inverse (k n : Nat) (bs : Bits n) (a : Bits n × Bits k) :
    unscan k n bs (scan k n bs a) = a ∧ scan k n bs (unscan k n bs a) = a := by
  induction n with
  | zero => rcases a with ⟨⟨⟩,z⟩; cases bs; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases bs with ⟨b,bs⟩
    rcases a with ⟨⟨v,vs⟩,z⟩
    constructor
    · obtain ⟨w,p,ep⟩ : ∃ w p, push b k (v,z) = (w,p) := ⟨_,_,rfl⟩
      obtain ⟨ws,q,es⟩ : ∃ ws q, scan k n bs (vs,p) = (ws,q) := ⟨_,_,rfl⟩
      have hp := (one_inverse b k (v,z)).1
      have hs := (ih bs (vs,p)).1
      rw [ep] at hp
      rw [es] at hs
      simp only [scan,ep,es,unscan,hs,hp]
    · obtain ⟨ws,q,es⟩ : ∃ ws q, unscan k n bs (vs,z) = (ws,q) := ⟨_,_,rfl⟩
      obtain ⟨w,p,ep⟩ : ∃ w p, pull b k (v,q) = (w,p) := ⟨_,_,rfl⟩
      have hp := (one_inverse b k (v,q)).2
      have hs := (ih bs (vs,z)).2
      rw [ep] at hp
      rw [es] at hs
      simp only [unscan,es,ep,scan,hp,hs]

def inside (r : Int → Bool) (i : Int) : (k : Nat) → Bits k
  | 0 => ()
  | k+1 => (r (i-1),inside r (i-1) k)

def samples (r : Int → Bool) (i : Int) (t : Nat) : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (evol r t i,samples r i (t+1) n)

theorem one_physical (r : Int → Bool) (t : Nat) (i : Int) (k : Nat) :
    push (evol r t i) k (evol r t (i-k-1),inside (evol r t) i k) =
    (evol r t (i-1),inside (evol r (t+1)) i k) := by
  induction k generalizing i with
  | zero => simp [inside,push]
  | succ k ih =>
    simp only [inside,push]
    rw [show i-(k+1:Nat)-1 = (i-1)-k-1 by omega, ih]
    simp [evol]

theorem block_physical (r : Int → Bool) (t : Nat) (i : Int) (k n : Nat) :
    scan k n (samples r i t n) (samples r (i-k-1) t n, inside (evol r t) i k) =
    (samples r (i-1) t n, inside (evol r (t+n)) i k) := by
  induction n generalizing t with
  | zero => simp [samples,scan]
  | succ n ih =>
    simp only [samples,scan,one_physical,ih]
    rw [show t+1+n=t+(n+1) by omega]

/-- At gap two, one observed black followed by either colour determines
the entire hidden history, including before that black. -/
theorem gap_two_determined (x y : Int → Bool) (i : Int) (n s : Nat) (hs : s<n)
    (ends : ∀ t ≤ n, evol x t (i-2) = evol y t (i-2) ∧ evol x t i = evol y t i)
    (black : evol x s i = true) : ∀ t ≤ n, evol x t (i-1) = evol y t (i-1) := by
  have mark (t : Nat) (ht : t<n) (hb : evol x t i = true) :
      evol x t (i-1) = evol y t (i-1) := by
    have eq := (ends (t+1) (by omega)).2
    have hy := (ends t (by omega)).2.symm.trans hb
    simp [evol,rule,hb,hy] at eq
    exact eq
  have pullWhite (a u v : Bool) (h : rule a u false = rule a v false) : u=v := by
    cases a <;> cases u <;> cases v <;> simp_all [rule]
  have back (t : Nat) (ht : t<n) (eq : evol x (t+1) (i-1) = evol y (t+1) (i-1)) :
      evol x t (i-1) = evol y t (i-1) := by
    cases h : evol x t i with
    | true => exact mark t ht h
    | false =>
      have hy := (ends t (by omega)).2.symm.trans h
      simp only [evol, show i-1-1=i-2 by omega, show i-1+1=i by omega,
        h,hy,(ends t (by omega)).1] at eq
      exact pullWhite _ _ _ eq
  have rewind (t : Nat) (ht : t≤n) (eq : evol x t (i-1) = evol y t (i-1)) :
      evol x 0 (i-1) = evol y 0 (i-1) := by
    induction t with
    | zero => exact eq
    | succ t ih => exact ih (by omega) (back t (by omega) eq)
  intro t ht
  induction t with
  | zero => exact rewind s (by omega) (mark s hs black)
  | succ t ih =>
    simp only [evol,show i-1-1=i-2 by omega,show i-1+1=i by omega,
      (ends t (by omega)).1,(ends t (by omega)).2,ih (by omega)]

end PairRateChannel

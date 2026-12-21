module
public import Wave
public import Finish

/-!
# First interruption from two arrival times

Use coordinates with W at 0 and time starting at 0. The triple in
the western calculation is in reverse order, front bit first.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Forecast
open Rule30Jen EastClock

def step (q : Int) (z : Triple) : Triple :=
  (rule z.1 (wave (q+1)) (wave (q+2)), rule z.2.1 z.1 (wave (q+1)),
    rule z.2.2 z.2.1 z.1)

def run (q : Int) (z : Triple) : Nat → Triple
  | 0 => z
  | k + 1 => step (q + 3*k) (run q z k)

theorem cong_run {q r : Int} (e : q%5 = r%5) (z : Triple) (k : Nat) :
    run q z k = run r z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, run, ih]
    have eq (i : Int) : wave (q + 3*k+i) = wave (r + 3*k+i) := by
      simp only [wave,decide_eq_decide]
      omega
    simp only [step,eq]

private theorem run_add (q : Int) (z : Triple) (k n : Nat) :
    run q z (k+n) = run (q + 3*k) (run q z k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc, run, ih, run,  show q + 3*↑(k+n) = q+3*↑k+3*↑n by omega]

set_option maxHeartbeats 1800000 in
private theorem ten : ∀ (q : Fin 5) (a b c : Bool),
    run (q.val : Int) (a,b,c) 10 = (a,b,c) := by decide +kernel

/-- No triangle needs to be evolved, even for a distant western error. -/
theorem short_run (q : Int) (z : Triple) (k : Nat) :
    run q z k = run q z (k%10) := by
  have rep (n : Nat) : run q z (n+10) = run q z n := by
    rw [run_add,cong_run (r:=(q+3*n)%5) (by omega)]
    have a := ten ⟨((q+3*n)%5).toNat,by omega⟩ (run q z n).1 (run q z n).2.1 (run q z n).2.2
    simpa only [Int.toNat_of_nonneg (show 0 ≤ (q+3*n)%5 by omega)] using a
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 10
    · rw [Nat.mod_eq_of_lt h]
    have a := rep (k-10)
    rw [show k-10+10=k by omega] at a
    rw [a,ih (k-10) (by omega), show (k-10)%10=k%10 by omega]

def start (r : Int → Bool) (d : Nat) : Triple :=
  (r (-d), r (-d-1), r (-d-2))

/-- An eastern calculation may assume the correct centre up to but
excluding the tick being requested. At B it sees a missed birth. -/
def Clock (x : History) (p B : Nat) : Prop :=
  ∀ k : Nat, k ≤ B → (∀ n : Nat, n < k → x n 1 = wave (p+2*(n:Int)+1)) →
    x k 2 = (if k = B then false else wave (p+2*(k:Int)+2)) ∧
      (k = B → wave (p+2*(k:Int)+2) = true)

structure Start (x : History) (p d : Nat) : Prop where
  pos : 0 < d
  same : ∀ i : Int, -(d:Int) < i → i ≤ 1 → x 0 i = wave (p+i)
  miss : x 0 (-d) ≠ wave ((p:Int)-d)

private def Strip (x : History) (p d t : Nat) : Prop :=
  (∀ i : Int, -(d:Int)+t < i → i ≤ 1 → x t i = wave (p+2*(t:Int)+i)) ∧
  x t (-(d:Int)+t) ≠ wave (p+2*(t:Int)+(-d+t)) ∧
  (x t (-(d:Int)+t), x t (-(d:Int)+t-1), x t (-(d:Int)+t-2)) =
    run ((p:Int)-d) (start (x 0) d) t

variable {x : History} {p d B : Nat}

private theorem strip (law : Law x) (s : Start x p d) (b : Clock x p B)
    (t : Nat) (ht : t ≤ d) (bt : t ≤ B) : Strip x p d t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero =>
      simpa [Strip,run,start,Int.sub_eq_add_neg] using And.intro s.same s.miss
    | succ n =>
      obtain ⟨a,c,v⟩ := ih n (by omega) (by omega) (by omega)
      have en := (b n (by omega) (fun i hi =>
        (ih i (by omega) (by omega) (by omega)).1 1 (by omega) (by omega))).1
      rw [ite_eq_right (by omega)] at en
      have S (i : Int) (l : -(d:Int)+n < i) (h : i ≤ 2) :
          x n i = wave (p+2*(n:Int)+i) := by
        by_cases e : i = 2
        · subst i; exact en
        exact a i l (by omega)
      let j : Int := -(d:Int)+n
      have u : j < 0 := by unfold j; omega
      have ja := S (j+1) (by unfold j; omega) (by omega)
      have jb := S (j+2) (by unfold j; omega) (by omega)
      have R (i : Int) : wave (p+2*↑(n+1:Nat)+i) =
          rule (wave (p+2*(n:Int)+(i-1))) (wave (p+2*(n:Int)+i)) (wave (p+2*(n:Int)+(i+1))) := by
        rw [show (p:Int)+2*↑(n+1:Nat)+i=p+2*(n:Int)+i+2 by omega, wave_step,
          Int.add_assoc _ i 1, show (p:Int)+2*↑n+i-1=p+2*(n:Int)+(i-1) by omega]
      refine ⟨?_,?_,?_⟩
      · intro i l h
        rw [law, R,S (i-1) (by omega) (by omega),S i (by omega) (by omega),
          S (i+1) (by omega) (by omega)]
      · rw [show -(d:Int)+↑(n+1:Nat)=j+1 by unfold j; omega,law,R,Int.add_sub_cancel,
          show j+1+1=j+2 by omega,ja,jb]
        intro e
        exact c ((show ∀ a b c d : Bool, rule a c d = rule b c d → a=b by decide) _ _ _ _ e)
      · rw [show -(d:Int)+↑(n+1:Nat)=j+1 by unfold j; omega,run,←v,
          law n (j+1),Int.add_sub_cancel,show j+1-2=j-1 by omega,law n j,law n (j-1),
          show j+1+1=j+2 by omega,show j-1-1=j-2 by omega,Int.sub_add_cancel,ja,jb]
        simp only [step,show (p:Int)-d+3*n+1=p+2*(n:Int)+(j+1) by unfold j; omega,
          show (p:Int)-d+3*n+2=p+2*(n:Int)+(j+2) by unfold j; omega]
        rfl


private theorem bridge (n : Nat) : wave n = bit n := by
  unfold wave bit
  rw [decide_eq_decide]
  omega

private theorem e_only (law : Law x) (s : Start x p d) (b : Clock x p B)
    (t : Nat) (ht : t ≤ d+1) (bt : t ≤ B) :
    x t 2 = (if t = B then false else bit (p+2*t+2)) ∧ (t = B → bit (p+2*t+2) = true) := by
  rw [←bridge]
  push_cast
  exact b t bt fun n hn => (strip law s b n (by omega) (by omega)).1 1 (by omega) (by omega)

private theorem agree (law : Law x) (s : Start x p d) (b : Clock x p B)
    (t : Nat) (ht : t < d) (bt : t < B) : triple x t 0 = motif (p+2*t) := by
  have a := (strip law s b t (by omega) (by omega)).1
  have c := (e_only law s b t (by omega) (by omega)).1
  rw [ite_eq_right (by omega)] at c
  simp only [triple,motif,Int.zero_add,Prod.mk.injEq]
  refine ⟨?_,?_,c⟩
  · rw [a 0 (by omega) (by omega),←bridge]
    simp
  rw [a 1 (by omega) (by omega),←bridge]
  simp

private theorem join {t : Nat} {z : Nat × Triple} (a : Band x 0 0 t) (e : FirstEmpty x t 0 z) :
    FirstEmpty x 0 0 (t+z.1,z.2) := by
  refine ⟨?_,e.2.1,by simpa using e.2.2⟩
  intro k hk
  change k < t+z.1 at hk
  by_cases u : k < t
  · exact a k u
  simpa only [Nat.zero_add,show t+(k-t)=k by omega] using e.1 (k-t) (by omega)

private theorem consistent (p : Nat) : active (motif p) (motif (p+2)) = true := by
  simp only [active,motif,bit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- The prediction takes only the launch row, phase, distance of the western
difference, and the time an eastern difference would take in isolation.
The return value counts completed active transitions *before* the first empty. -/
def guess (r : Int → Bool) (p d B : Nat) : Nat × Triple :=
  let t := min d B - 1
  let z := run ((p:Int)-d) (start r d) (t%10)
  let a := finish (p+2*t) (decide (B ≤ d)) z.2.2 z.2.1
    (if t+2 = B then false else bit (p+2*(t+2)+2))
  (t+a.1,a.2)

/-- Whichever side gets in first, both the date and the complete set of
interrupting columns follow from two independent one-sided calculations. -/
theorem combined (law : Law x) (s : Start x p d) (b : Clock x p B) (bp : 0 < B) :
    FirstEmpty x 0 0 (guess (x 0) p d B) := by
  have dp := s.pos
  let t := min d B - 1
  have lt : t < d := by unfold t; omega
  have rt : t < B := by unfold t; omega
  have good := agree law s b t lt rt
  have band : Band x 0 0 t := by
    intro i hi
    rw [Nat.zero_add,agree law s b i (by omega) (by omega),
      agree law s b (i+1) (by omega) (by omega),show p+2*(i+1)=p+2*i+2 by omega]
    exact consistent _
  have z := e_only law s b (t+1) (by omega) (by omega)
  rw [show p+2*(t+1)+2 = p+2*t+4 by omega] at z
  have e : xor (x (t+1) 2) (bit (p+2*t+4)) = decide (B≤d) := by
    rw [z.1]
    by_cases h : B≤d
    · rw [ite_eq_left (by unfold t; omega),z.2 (by unfold t; omega),decide_eq_true h]
      rfl
    rw [ite_eq_right (by unfold t; omega),decide_eq_false h]
    cases bit (p+2*t+4) <;> rfl
  have gone : triple x (t+1) 0 ≠ motif (p+2*t+2) := by
    intro eq
    by_cases bd : B≤d
    · have h : x (t+1) 2 = bit (p+2*t+4) := congrArg (fun u => u.2.2) eq
      rw [h,decide_eq_true bd] at e
      exact (show ∀ a : Bool, xor a a ≠ true by decide) _ e
    have h : x (t+1) 0 = bit (p+2*t+2) := congrArg Prod.fst eq
    have a := (strip law s b (t+1) (by omega) (by omega)).2.1
    rw [show -(d:Int)+↑(t+1:Nat)=0 by unfold t; omega,h,←bridge] at a
    apply a
    congr 1
  have f := first_exit law good gone
  rw [Int.zero_add,e] at f
  apply join band
  by_cases h : B≤d
  · simp only [decide_eq_true h,finish,↓reduceIte] at f ⊢
    exact f
  have left := (strip law s b t (by omega) (by omega)).2.2
  rw [show -(d:Int)+↑t = -1 by unfold t; omega, short_run] at left
  have right := (e_only law s b (t+2) (by unfold t; omega) (by unfold t; omega)).1
  rw [right] at f
  rw [←left]
  exact f

/-- Exact prefix through a western arrival, before any eastern arrival. -/
theorem before_west (law : Law x) (s : Start x p d) (b : Clock x p B) (bd : d < B) :
    (∀ k, k < d → triple x k 0 = motif (p+2*k)) ∧
    triple x d 0 = (!bit (p+2*d),bit (p+2*d+1),bit (p+2*d+2)) := by
  refine ⟨fun k hk => agree law s b k hk (by omega),?_⟩
  obtain ⟨h,g,_⟩ := strip law s b d (by omega) (by omega)
  have m := h 1 (by omega) (by omega)
  have e := (e_only law s b d (by omega) (by omega)).1
  rw [ite_eq_right (by omega)] at e
  rw [show -(d:Int)+↑d = 0 by omega,Int.add_zero] at g
  simp only [triple,Int.zero_add,Prod.mk.injEq]
  refine ⟨?_,?_,e⟩
  · rw [←bridge]
    push_cast
    generalize x d 0 = a, wave ((p:Int)+2*d) = c at *
    cases a <;> cases c <;> first | rfl | contradiction
  rw [←bridge]
  push_cast
  exact m

theorem near_five {q : Int} (h : q%5=2) (a b : Bool) {k : Nat}
    (r : k=4 ∨ k=9) : (run q (false,a,b) k).2.1 = !a := by
  rw [cong_run (r:=2) (by omega)]
  rcases r with e|e <;> subst k <;> cases a <;> cases b <;> decide +kernel

end Ruliology.CellularAutomata.Rule30EventWords.Forecast

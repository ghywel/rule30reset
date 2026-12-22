module
public import Three

/-!
# Recovering the original row from a travelling pair

Twenty-one dates give the original eastern bit. Each further three give
another. The bounds are sharp at every distance. A maximum delay forces
the initial defect to have phase 2 and to begin the six-bit word 010001.
Conversely, with the wave to its west this word realizes the maximum,
regardless of everything to its east.

A triple that stays active forever forces an exact global travelling row
on the next tick.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

def Wave (x : Int → Bool) : Prop := ∃ p : Int, ∀ i : Int, x i = decide ((i+p)%5<3)

private theorem wave_bit (p : Int) :
    rule (decide ((p-1)%5<3)) (decide (p%5<3)) (decide ((p+1)%5<3)) =
      decide ((p+2)%5<3) := by
  rw [Int.sub_emod p 1,Int.add_emod p 1,Int.add_emod p 2]
  have h : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  rcases h with e|e|e|e|e <;> rw [e] <;> decide

theorem wave_step {x : Int → Bool} (h : Wave x) : Wave (evol x 1) := by
  obtain ⟨p,h⟩ := h
  refine ⟨p+2,fun i => ?_⟩
  change rule (x (i-1)) (x i) (x (i+1)) = _
  rw [h,h,h,show i-1+p=i+p-1 by omega,show i+1+p=i+p+1 by omega,
    show i+(p+2)=i+p+2 by omega,wave_bit]

private def cone (f : Nat → Bool) : Nat → Nat → Bool
  | 0, m => f m
  | t+1, m => rule (cone f t m) (cone f t (m+1)) (cone f t (m+2))

private theorem cone_agree {f g : Nat → Bool} (a : ∀ i, i<12 → f i=g i)
    (t m : Nat) (b : m+2*t<12) : cone f t m = cone g t m := by
  induction t generalizing m with
  | zero => exact a _ (by omega)
  | succ t ih => rw [cone,cone,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private def scan (p : Nat) (f : Nat → Bool) (t : Nat) : Bool :=
  (cone f t 0 == bit (p+3*t)) && (cone f t 1 == bit (p+3*t+1))

private def obs (p : Nat) (f : Nat → Bool) : Bool :=
  scan p f 1 && scan p f 2 && scan p f 3 && scan p f 4 && (cone f 5 0 == bit (p+3*5))

private def trial (p : Nat) (a b c d e f g h i : Bool) : Nat → Bool
  | 0 => bit p
  | 1 => bit (p+1)
  | 2 => !bit (p+2)
  | 3 => a
  | 4 => b
  | 5 => c
  | 6 => d
  | 7 => e
  | 8 => f
  | 9 => g
  | 10 => h
  | _ => i

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ (p : Fin 5) (a b c d e f g h i : Bool),
    obs p.val (trial p.val a b c d e f g h i) = true →
      cone (trial p.val a b c d e f g h i) 5 1 ≠ bit (p.val+(3*5+1)) ∧
      p.val=0 ∧ a=true ∧ b=false ∧ c=false ∧ d=false ∧ e=true := by decide +kernel

variable {x : History} {s N p : Nat} {j : Int}

/-- The original eastern defect must launch 010001. -/
theorem first_word (law : Law x) (h : Pair x s j N p) (len : 20≤N)
    (bad : x s (j+2) ≠ bit (p+2)) :
    x (s+5) (j+5+1) ≠ bit (p+3*5+1) ∧
    p%5=0 ∧ x s (j+2)=false ∧ x s (j+3)=true ∧ x s (j+4)=false ∧
      x s (j+5)=false ∧ x s (j+6)=false ∧ x s (j+7)=true := by
  let f := fun m : Nat => x s (j+m)
  let v : Fin 5 := ⟨p%5,by omega⟩
  let g := trial v.val (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)
  have reduce (m : Nat) : bit (p+m)=bit (v.val+m) := by
    unfold bit v;rw [decide_eq_decide];simp only;omega
  have match0 : ∀ i, i<12 → f i=g i := by
    intro i hi
    have h₀ := h 0 (by omega)
    change x s j = bit (p+0) ∧ x s (j+1) = bit (p+1) at h₀
    rw [reduce,reduce] at h₀
    rw [reduce] at bad
    have d : x s (j+2) = !bit (v.val+2) := by
      cases e : bit (v.val+2) <;> simp_all only [Bool.not_false,Bool.not_true,
        Bool.not_eq_true,Bool.not_eq_false]
    match i with
    | 0 => simpa [f,g,trial] using h₀.1
    | 1 => exact h₀.2
    | 2 => exact d
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | n+12 => omega
  have a (t m : Nat) : cone f t m = x (s+t) (j+t+m) := by
    induction t generalizing m with
    | zero => simp [cone,f]
    | succ t ih =>
      rw [cone,ih,ih,ih,←Nat.add_assoc,law,
        show j+↑(t+1:Nat)+m-1=j+t+m by omega,
        show j+↑(t+1:Nat)+m+1=j+t+↑(m+2:Nat) by omega,
        show j+↑(t+1:Nat)+m=j+t+↑(m+1:Nat) by omega]
  have check (t : Nat) (b : t≤4) : scan v.val g t=true := by
    have u := east_many law h t 0 (by omega)
    unfold scan
    rw [←cone_agree match0 _ _ (by omega),←cone_agree match0 _ _ (by omega),a,a]
    simp only [Nat.mul_zero,Nat.add_zero] at u
    rw [Int.natCast_zero,Int.add_zero,Int.natCast_one,u.1,u.2,reduce (3*t),beq_self_eq_true,
      Nat.add_assoc p, Nat.add_assoc v.val, reduce (3*t+1), beq_self_eq_true]
    rfl

  have vfy : obs v.val g=true := by
    unfold obs
    rw [check 1 (by decide),check 2 (by decide),check 3 (by decide),check 4 (by decide),
      ←cone_agree match0 5 0 (by omega),a]
    have u := (east_many law h 4 1 (by omega)).2
    change x (s+4+1) (j+4+1)=bit (p+3*4+2*1+1) at u
    rw [show s+5=s+4+1 by omega,show j+↑(5:Nat)+↑(0:Nat)=j+4+1 by omega,u,
      ←reduce (3*5)]
    simp only [show p+3*4+2*1+1=p+3*5 by omega,beq_self_eq_true,Bool.and_true]
  have C := certificate v (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) vfy
  have fail : cone g 5 1 ≠ bit (v.val+(3*5+1)) := C.1
  rw [←cone_agree match0 _ _ (by omega),a,←reduce,←Nat.add_assoc] at fail
  have u : bit (p+2)=true := by rw [reduce,C.2.1];decide
  rw [u] at bad
  exact ⟨fail,C.2.1,Bool.eq_false_iff.mpr bad,C.2.2⟩

theorem original (law : Law x) (h : Pair x s j N p) (len : 21≤N) :
    x s (j+2) = bit (p+2) := by
  apply Classical.byContradiction
  intro bad
  exact (first_word law h (by omega) bad).1 (east_many law h 5 0 (by omega)).2

/-- No loss of the first date. When there are at least 21 dates, remove
only the last three. -/
theorem same_start (law : Law x) (h : Pair x s j N p) (len : 21≤N) :
    Pair x s (j+1) (N-3) (p+1) := by
  intro k u
  cases k with
  | zero =>
    rw [show j+1+1=j+2 by omega]
    exact ⟨(h 0 (by omega)).2,original law h len⟩
  | succ k =>
    rw [show s+(k+1)=s+1+k by omega,show p+1+2*(k+1)=p+3+2*k by omega]
    exact east law h k (by omega)

/-- For every distance, a wrong initial bit hidden for the maximal
number of dates forces both the phase and the next five bits. -/
theorem unique_launch (law : Law x) (m : Nat)
    (h : Pair x s j (3*m+20) p) (bad : x s (j+m+2) ≠ bit (p+m+2)) :
    (p+m)%5=0 ∧ x s (j+m+2)=false ∧ x s (j+m+3)=true ∧ x s (j+m+4)=false ∧
      x s (j+m+5)=false ∧ x s (j+m+6)=false ∧ x s (j+m+7)=true := by
  have q : Pair x s (j+m) 20 (p+m) := by
    induction m generalizing j p with
    | zero => simpa using h
    | succ m ih =>
      have v := same_start law h (by omega)
      rw [show 3*(m+1)+20-3=3*m+20 by omega] at v
      rw [show j+↑(m+1:Nat)=j+1+m by omega,show p+(m+1)=p+1+m by omega] at bad ⊢
      exact ih v bad
  exact (first_word law q (by omega) bad).2

/-- The m-th eastern cell on the *same* row. Cell one lies just beyond the pair. -/
theorem reach (law : Law x) (h : Pair x s j N p) (m : Nat) (budget : 3*m+18≤N) :
    x s (j+m+1) = bit (p+m+1) := by
  induction m generalizing j p N with
  | zero => simpa using (h 0 (by omega)).2
  | succ m ih =>
    rw [show j+↑(m+1:Nat)+1=j+1+m+1 by omega,show p+(m+1)+1=p+1+m+1 by omega]
    exact ih (same_start law h (by omega)) (by omega)

theorem pair_wave (law : Law x) (h : ∀ n, Pair x s j n p) : Wave (x s) := by
  refine ⟨(p:Int)-j,fun i => ?_⟩
  by_cases east : j<i
  · let m := (i-j-1).toNat
    have g := reach law (h (3*m+18)) m (by omega)
    rw [show j+m+1=i by unfold m;omega] at g
    rw [g,bit,decide_eq_decide];unfold m;omega
  let m := (j-i).toNat
  have g := (west_many law (h (m+1)) m 0 (by omega)).1
  rw [show j-m=i by unfold m;omega,Nat.add_zero] at g
  rw [g,bit,decide_eq_decide];unfold m;omega

/-- If one triple never again has an empty transition, the *entire*
next row is an exact translate of 11100. -/
theorem triple_wave (law : Law x) (h : ∀ n, Band x s j n) : Wave (x (s+1)) := by
  apply pair_wave (j:=j+1) (p:=phase (triple x s j)+3) law
  intro n k b
  exact band_pair law (h (n+3)) (by omega) _ (by omega)

theorem all_active (law : Law x) (h : Wave (x s)) (i : Int) (n : Nat) :
    Band x s i n := by
  have a (k : Nat) : Wave (x (s+k)) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [←Nat.add_assoc,show x (s+k+1)=evol (x (s+k)) 1 from funext (law _)]
      exact wave_step ih
  intro k _
  obtain ⟨p,w⟩ := a k
  have b (j : Int) : (x (s+k) j || x (s+k+1) j) = true := by
    rw [law,w,w,w,show j-1+p=j+p-1 by omega,show j+1+p=j+p+1 by omega,wave_bit,
      Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    omega
  simp only [active,triple,b,Bool.and_true]

theorem active_iff (law : Law x) :
    (∃ s j, ∀ n, Band x s j n) ↔ ∃ s, Wave (x s) := by
  constructor
  · rintro ⟨s,j,h⟩; exact ⟨s+1,triple_wave law h⟩
  rintro ⟨s,h⟩;exact ⟨s,0,all_active law h 0⟩

end Ruliology.CellularAutomata.Rule30EventWords

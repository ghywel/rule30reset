module
public import Three

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

variable {x : History} {s N : Nat} {j : Int} {p : Nat}

/-- A white centre at the launch leaves just phases 3 and 4. -/
theorem launches (law : Law x) (h : Band x s j N) (len : 3 ≤ N) (white : x s (j+1) = false) :
    ∃ q, (q = 3 ∨ q = 4) ∧ ∀ k, k < N → x (s+k) (j+1) = bit (q+2*k) := by
  have f := (first law (s:=s) (j:=j) (fun i u => h i (by omega))).1
  have aux : ∀ a b c : Bool, let z := (a,b,c)
    (z = motif (phase z) ∨ z = (false,true,false)) → b=false →
    (phase z + 1=3 ∨ phase z + 1=4) ∧ b=bit (phase z+1) := by decide
  have a := aux _ _ _ f white
  refine ⟨phase (triple x s j)+1,a.1,?_⟩
  intro k hk
  cases k with
  | zero => exact a.2
  | succ k =>
    have b := ((band_pair law h len) k (by omega)).1
    rw [show s+(k+1)=s+1+k by omega,show phase (triple x s j)+1+2*(k+1) =
      phase (triple x s j)+3+2*k by omega]
    exact b

private theorem tiles (p : Nat) :
    (∀ b, rule (initialBit b p) (initialBit b (p+1)) (initialBit b (p+2)) = bit (p+3)) ∧
    (bit p || bit (p+2)) = true := by
  have e (k : Nat) : (p+k)%5 = (p%5+k)%5 := by omega
  simp only [initialBit,bit,e 1,e 2,e 3]
  generalize hp : p%5=n
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases this with a|a|a|a|a <;> rw [a] <;> decide

private theorem spread (law : Law x)
    (a : ∀ k : Nat, x s k = initialBit b (p+k)) (k : Nat) :
    x (s+1) ((k+1:Nat):Int) = bit (p+3+k) := by
  rw [law,show ((k+1:Nat):Int)-1=k by omega,show ((k+1:Nat):Int)+1=((k+2:Nat):Int) by omega,
    a,a,a,←Nat.add_assoc,←Nat.add_assoc,show p+3+k=p+k+3 by omega]
  exact (tiles _).1 b

private theorem make_right (law : Law x)
    (a : ∀ k : Nat, x 0 k = initialBit true (p+3+k))
    (c : ∀ i, i<N → x (1+i) 0 = bit (p+2*i)) :
    ∀ i, i<N → ∀ k : Nat, x (1+i) k = bit (p+2*i+k) := by
  intro i
  induction i with
  | zero =>
    intro h k
    cases k with
    | zero => exact c 0 h
    | succ k =>
      rw [spread law a k]
      unfold bit
      rw [show (p+3+3+k)%5=(p+2*0+(k+1))%5 by omega]
  | succ i ih =>
    intro h k
    cases k with
    | zero => exact c _ h
    | succ k =>
      have d : ∀ k : Nat, x (1+i) k = initialBit false (p+2*i+k) := ih (by omega)
      rw [←Nat.add_assoc,spread law d k,show p+2*i+3+k=p+2*(i+1)+(k+1) by omega]

private theorem make_band (law : Law x)
    (r : ∀ i, i<N → ∀ k : Nat, x (1+i) k = bit (p+2*i+k))
    (end1 : x (1+(N-1)) 0 = true) (end0 : x (1+N) 0 = false) :
    Band x 1 (-1) N := by
  have c (i : Nat) (h : i<N) : x (1+i) 0 = bit (p+2*i) := r i h 0
  have e (i : Nat) (h : i≤N) : x (1+i) 1 = bit (p+2*i+1) := by
    cases i with
    | zero =>
      have pos : 0<N := by
        apply Classical.byContradiction; intro h
        have q : N=0 := by omega
        rw [q] at end1 end0
        exact Bool.false_ne_true (end0.symm.trans end1)
      exact r 0 pos 1
    | succ i =>
      have d : ∀ k : Nat, x (1+i) k = initialBit false (p+2*i+k) := r i (by omega)
      rw [←Nat.add_assoc,show p+2*(i+1)+1=p+2*i+3+0 by omega]
      exact spread law d 0
  have w (i : Nat) (h : i+1<N) : x (1+i) (-1) = bit (p+2*i+4) := by
    have g := law (1+i) 0
    rw [Nat.add_assoc,c _ h,c i (by omega),show (0:Int)+1=1 by omega,e i (by omega)] at g
    rw [show p+2*(i+1)=p+2*i+2 by omega] at g
    have u : ∀ a b c : Bool, a=xor (rule a b c) (b || c) := rule_left
    have q := u (x (1+i) (0-1)) (bit (p+2*i)) (bit (p+2*i+1))
    rw [←g] at q
    have u' := u (bit (p+2*i+4)) (bit (p+2*i+5)) (bit (p+2*i+6))
    have z : rule (bit (p+2*i+4)) (bit (p+2*i+5)) (bit (p+2*i+6)) =
        bit (p+2*i+7) := (tiles (p+2*i+4)).1 false
    rw [z, show bit (p+2*i+5) = bit (p+2*i) by simp [bit],
      show bit (p+2*i+6) = bit (p+2*i+1) by unfold bit; rw [show (p+2*i+6)%5=(p+2*i+1)%5 by omega],
      show bit (p+2*i+7) = bit (p+2*i+2) by unfold bit; rw [show (p+2*i+7)%5=(p+2*i+2)%5 by omega]] at u'
    exact q.trans u'.symm
  intro i hi
  have wt : x (1+(N-1)) (-1) = true := by
    have z := law (1+(N-1)) 0
    rw [show 1+(N-1)+1=1+N by omega,end0,end1] at z
    exact (show ∀ a b, false = rule a true b → a=true by decide) _ _ z
  simp only [active,triple,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
    Nat.add_assoc,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h : i+2<N
    · rw [w i (by omega),w _ h,show p+2*(i+1)+4=p+2*i+4+2 by omega]
      exact (tiles _).2
    · have a : i=N-1 ∨ i+1=N-1 := by omega
      rcases a with a|a
      · rw [a,wt,Bool.true_or]
      · rw [a,wt,Bool.or_true]
  · by_cases h : i+1<N
    · rw [c i hi,c _ h,show p+2*(i+1)=p+2*i+2 by omega]
      exact (tiles _).2
    · rw [show i=N-1 by omega,end1,Bool.true_or]
  · rw [e i (by omega),e (i+1) (by omega),show p+2*(i+1)+1=p+2*i+1+2 by omega]
    exact (tiles _).2

/-- The exact language of complete centre words with active neighbours.
Tick zero is the first of the two zeros before the birth, tick one is the
second, and the word itself occupies ticks 2 through N+1. -/
theorem flanked_iff (len : 2 ≤ N) (c : Nat → Bool) (c₀ : c 0 = false) (c₁ : c 1 = false)
    (last : c (1+(N-1)) = true) (death : c (1+N) = false) (_stop : c (1+N+1) = false) :
    (∃ r, (∀ t, evol r t 0 = c t) ∧ Band (evol r) 1 (-1) N) ↔
      ∃ p, (p=3 ∨ p=4) ∧ ∀ k, k<N → c (1+k) = bit (p+2*k) := by
  constructor
  · rintro ⟨r,m,h⟩
    by_cases two : N=2
    · subst N
      refine ⟨3,Or.inl rfl,?_⟩
      intro k hk
      have e : k=0 ∨ k=1 := by omega
      rcases e with e|e
      · subst k
        exact c₁
      · subst k
        exact last
    obtain ⟨q,a,b⟩ := launches (law_evol r) h (by omega) ((m 1).trans c₁)
    exact ⟨q,a,fun k hk => (m _).symm.trans (b k hk)⟩
  · rintro ⟨q,a,b⟩
    let R (j : Int) := initialBit true (q+3+j.toNat)
    have re := realize R c
    let x := evol (conf R c)
    have law : Law x := law_evol _
    have z : ∀ k : Nat, x 0 k = initialBit true (q+3+k) := by
      intro k
      by_cases h : k = 0
      · subst k
        have zz : x 0 0 = false := (re.2 0).trans c₀
        rw [Int.ofNat_zero, zz]
        rcases a with a|a <;> subst q <;> decide
      · have y := re.1 (k:Int) (by omega)
        unfold R at y
        rw [Int.toNat_natCast] at y
        exact y
    have g := make_right law z (N:=N) (fun i hi => (re.2 _).trans (b i hi))
    exact ⟨conf R c,re.2,make_band law g ((re.2 _).trans last) ((re.2 _).trans death)⟩

end Ruliology.CellularAutomata.Rule30EventWords

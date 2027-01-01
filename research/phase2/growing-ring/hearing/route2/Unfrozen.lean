module

public import Rigidity

/-! A constant column gives a pair with period dividing four.
    This is incompatible with the two-colour wall theorem. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Hearing Rule30MultiStrainHealing

variable {x : Space} {b c a : Int} {S T : Nat}

private def pack (x : Space) (b : Int) (t : Nat) : Nat :=
  pack5 (x t (b+1)) (x t (b+2)) (x t (b+3)) (x t (b+4)) (x t (b+5))

private theorem pack_run (hx : LeftOf c x) (far : b+6 ≤ c)
    (h : ∀ t, S ≤ t → x t b = true) (n t : Nat) (ht : S ≤ t) :
    runFive n (fun r => x (t+r) (b+6)) (pack x b t) = pack x b (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have step : ∀ a b c d e f : Bool, fiveShieldStep (pack5 a b c d e) f =
        pack5 (rule true a b) (rule a b c) (rule b c d) (rule c d e) (rule d e f) := by decide +kernel
    have one : fiveShieldStep (pack x b t) (x t (b+6)) = pack x b (t+1) := by
      unfold pack
      rw [step,hx _ (b+1) (by omega), hx _ (b+2) (by omega),hx _ (b+3) (by omega),
          hx _ (b+4) (by omega),hx _ (b+5) (by omega),
          show b+1-1=b by omega,show b+2-1=b+1 by omega,show b+3-1=b+2 by omega,
          show b+4-1=b+3 by omega,show b+5-1=b+4 by omega,h t ht]
      rw [show b+1+1=b+2 by omega, show b+2+1=b+3 by omega, show b+3+1=b+4 by omega,
        show b+4+1=b+5 by omega, show b+5+1=b+6 by omega]
    rw [runFive,Nat.add_zero,one,show t+(n+1)=t+1+n by omega,← ih (t+1) (by omega)]
    congr 1
    funext i
    rw [show t+(i+1)=t+1+i by omega]

private theorem far_black (hx : LeftOf c x) (far : b+6 ≤ c)
    (h : ∀ t, S ≤ t → x t b = true) :
    ∃ M, ∀ t, M ≤ t → x t (b+1) = false := by
  obtain ⟨n,_,v,w⟩ := five_cell_shielded_dag_contraction (x S (b+1)) (x S (b+2)) (x S (b+3))
    (x S (b+4)) (x S (b+5)) (fun r => x (S+r) (b+6))
  have eq := pack_run hx far h n S (by omega)
  unfold pack at eq
  rw [eq] at v w
  have bits : ∀ a b c d e : Bool, (pack5 a b c d e).testBit 0 = a ∧
      (pack5 a b c d e).testBit 1 = b := by decide +kernel
  rw [(bits _ _ _ _ _).1] at v
  rw [(bits _ _ _ _ _).2] at w
  have pair : ∀ t, S+n ≤ t → x t (b+1) = false ∧ x t (b+2) = true := by
    intro t ht
    induction ht with
    | refl => exact ⟨v,w⟩
    | @step t ht ih =>
      change S+n ≤ t at ht
      rw [hx t (b+1) (by omega),hx t (b+2) (by omega),show b+1-1=b by omega,
        show b+1+1=b+2 by omega,show b+2-1=b+1 by omega,ih.1,ih.2,h _ (by omega)]
      exact ⟨rfl,rfl⟩
  exact ⟨S+n,fun t ht => (pair t ht).1⟩

private def first (w : Bool) : Nat → List Bool → Bool
  | 0,L => L.headD false
  | n+1,L => first w n (Rule30BlackRuns.stepRow true (L++[w]))

private def read (x : Space) (t : Nat) (j : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x t j :: read x t (j+1) n

private theorem update (hx : LeftOf c x) (t : Nat) (j : Int)
    (n : Nat) (e : j+n=c) (w : Bool) (hw : x t c=w) :
    Rule30BlackRuns.stepRow (x t (j-1)) (read x t j n ++ [w]) = read x (t+1) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have a := ih (j+1) (by omega)
    rw [show j+1-1=j by omega] at a
    cases n with
    | zero =>
      have y : x t (j+1) = w := by rw [show j+1=c by omega,hw]
      simp [read,Rule30BlackRuns.stepRow,hx t j (by omega),y]
    | succ n =>
      rw [read,List.cons_append,read,List.cons_append] at *
      rw [Rule30BlackRuns.stepRow,a,read,read,hx t j (by omega)]


private theorem near_black (hx : LeftOf c x) (pos : b+1 < c) (small : c ≤ b+5)
    {w : Bool} (wall : ∀ t, S ≤ t → x t c = w)
    (h : ∀ t, S ≤ t → x t b = true) :
    ∀ t, S+11 ≤ t → x (t+4) (b+1) = x t (b+1) := by
  have ends : ∀ w, ∀ n : Fin 4, ∀ L ∈ allLists (n.val+1), first w 15 L = first w 11 L := by
    decide +kernel
  let j := (c-b-2).toNat
  have term (r t : Nat) (l : S ≤ t) :
      first w r (read x t (b+1) (j+1)) = x (t+r) (b+1) := by
    induction r generalizing t with
    | zero => rfl
    | succ r ih =>
      have a := update hx t (b+1) (j+1) (by unfold j; omega) w (wall t l)
      rw [show b+1-1=b by omega,h t l] at a
      rw [first,a,ih _ (by omega),show t+1+r=t+(r+1) by omega]
  intro t ht
  have mem := mem_allLists (read x (t-11) (b+1) (j+1))
  have len (i : Int) (n : Nat) : (read x (t-11) i n).length = n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [read,ih]
  rw [len] at mem
  have eq := ends w ⟨j,by unfold j; omega⟩ _ mem
  rw [term _ _ (by omega),term _ _ (by omega),show t-11+15=t+4 by omega,show t-11+11=t by omega] at eq
  exact eq

/-- Neither colour can freeze anywhere west of a wall of either eventual colour. -/
theorem unfrozen (hx : LeftOf c x) {W : Nat} {w : Bool} (wall : ∀ t, W ≤ t → x t c = w)
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) (bc : b < c) (v : Bool) :
    ¬ ∀ t, S ≤ t → x t b = v := by
  intro h
  let A := S+W
  have short : ∀ m, A ≤ m → (∀ t, m ≤ t → x (t+4) (b+1) = x t (b+1)) → False := by
    intro m am rep
    have g := pair_min hx w wall (b := b+1) (by omega) (by decide : 0 < 4) rep
      (fun t ht => by rw [show b+1-1=b by omega,h _ (by unfold A at *; omega),
        h _ (by unfold A at *; omega)]) black
    omega
  by_cases e : b+1=c
  · exact short A (by omega) (fun t ht => by rw [e,wall _ (by unfold A at *; omega),
      wall _ (by unfold A at *; omega)])
  cases v with
  | false =>
    by_cases d : ∃ i, A ≤ i ∧ x i (b+1) = true
    · obtain ⟨i,l,g⟩ := d
      have all (t : Nat) (lt : i ≤ t) : x t (b+1) = true := by
        induction lt with
        | refl => exact g
        | @step t ht ih =>
          change i ≤ t at ht
          rw [hx t _ (by omega),show b+1-1=b by omega,h _ (by unfold A at *; omega),ih]
          rfl
      exact short i l (fun t ht => by rw [all _ (by omega),all _ ht])
    have all (t : Nat) (l : A ≤ t) : x t (b+1) = false := by
      cases u : x t (b+1) with
      | false => rfl
      | true => exact False.elim (d ⟨t,l,u⟩)
    exact short A (by omega) (fun t ht => by rw [all _ (by omega),all _ ht])
  | true =>
    by_cases far : b+6 ≤ c
    · obtain ⟨m,g⟩ := far_black hx far h
      exact short (A+m) (by omega) (fun t ht => by rw [g _ (by omega),g _ (by omega)])
    exact short (A+11) (by omega) (near_black hx (by omega) (by omega)
      (fun t l => wall t (by unfold A at *; omega)) (fun t l => h t (by unfold A at *; omega)))


/-- On the full line even a single eventually constant column is
    incompatible with the moving black diagonal. -/
theorem full_unfrozen (hx : Full x) (black : ∀ t : Nat, T ≤ t → x t (a-t) = true)
    (b : Int) (S : Nat) (v : Bool) : ¬ ∀ t, S ≤ t → x t b = v := by
  intro h
  have ban (w : Bool) (m : Nat) (rep : ∀ t, m ≤ t → x t (b+1) = w) : False :=
    unfrozen (c := b+1) (fun t j _ => hx t j) rep black (b := b) (by omega) v h
  cases v with
  | true =>
    obtain ⟨m,r⟩ := far_black (c := b+6) (fun t j _ => hx t j) (by omega) h
    exact ban false m r
  | false =>
    by_cases d : ∃ t, S ≤ t ∧ x t (b+1) = true
    · obtain ⟨t,g,u⟩ := d
      apply ban true t
      intro i hi
      induction hi with
      | refl => exact u
      | @step j hj ih =>
        change t ≤ j at hj
        rw [hx,show b+1-1=b by omega,h _ (by omega),ih]; rfl
    exact ban false S (fun t ht => by
      cases e : x t (b+1)
      · rfl
      · exact False.elim (d ⟨t,ht,e⟩))

end Ruliology.CellularAutomata.Rule30ShortPair

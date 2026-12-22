module
public import Prefix

/-!
# Exponentially few western starts survive to their width, even allowing any east

Exclude only the kit's golden obstruction in its M320 form (aBa).
The west-neighbour trace W and the initial centre colour determine every
site in the initial western cone up to the quiet horizon. Four states
therefore bound the number of possible western starts, with no need to
enumerate the right halves.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.West
open Rule30Jen Rule30Realization

private inductive State where
  | B | Z | A | AB
  deriving DecidableEq

private def start (c : Bool) : State := if c then .B else .Z

private def low : State → State
  | .Z => .A
  | _ => .B

private def high : State → State
  | .B => .Z
  | .A => .AB
  | _ => .B

private def Ready (x : History) (t : Nat) : State → Prop
  | .B => x t 0 = true
  | .Z => x t 0 = false
  | .A => x t 0 = true ∧ ∃ r, t = r+1 ∧ symOf x r = .a
  | .AB => x t 0 = false ∧ ∃ r, t = r+2 ∧ symOf x r = .a ∧ symOf x (r+1) = .B

private theorem next {x : History} {t : Nat} {s : State}
    (law : Law x) (ok : Ready x t s)
    (q : ¬ (x t 0 = false ∧ x (t+1) 0 = false)) :
    (x t (-1) = false → s ≠ .AB ∧ Ready x (t+1) (low s)) ∧
    (x t (-1) = true → Ready x (t+1) (high s)) := by
  have step : x (t+1) 0 = (if x t 0 then !x t (-1) else true) := by
    have e := (cstep_left law t q).symm
    simpa [cstep,left] using e
  cases s with
  | B =>
    have h : x t 0 = true := ok
    simp [Ready,low,high,step,h]
  | Z =>
    have h : x t 0 = false := ok
    constructor
    · intro w
      exact ⟨by decide,by simp [step,h],t,rfl,by simp [symOf,h,w]⟩
    · intro _
      show x (t+1) 0 = true
      simp [step,h]
  | A =>
    obtain ⟨h,r,eq,pr⟩ := ok
    constructor
    · intro w
      exact ⟨by decide,show x (t+1) 0 = true by simp [step,h,w]⟩
    · intro w
      subst t
      exact ⟨by simp [step,h,w],r,rfl,pr,by simp [symOf,h]⟩
  | AB =>
    obtain ⟨h,r,eq,a,b⟩ := ok
    subst t
    constructor
    · intro w
      have reads : Reads x r [.a,.B,.a] :=
        ⟨a,b,by simp [symOf,h,w],trivial⟩
      exfalso
      apply golden x law r reads
      have mid := symOf_B b
      exact Quiet.cons (by simp [mid]) (Quiet.cons (by simp [mid])
        (Quiet.cons q (fun k hk => absurd hk (Nat.not_lt_zero k))))
    · intro _
      show x (r+2+1) 0 = true
      simp [step,h]

private def cover : Nat → State → List (Nat → Bool)
  | 0,_ => [fun _ => false]
  | n+1,s =>
    (if s = .AB then [] else (cover n (low s)).map (prepend false)) ++
      (cover n (high s)).map (prepend true)

private theorem cover_complete {x : History} (law : Law x) {n t : Nat} {s : State}
    (q : Quiet x t n) (ok : Ready x t s) :
    ∃ u ∈ cover n s, ∀ k, k < n → u k = x (t+k) (-1) := by
  induction n generalizing t s with
  | zero => exact ⟨fun _ => false,by simp [cover],fun k hk => by omega⟩
  | succ n ih =>
    have d := next law ok (q 0 (by omega))
    have cons (u : Nat → Bool) (p : ∀ k, k < n → u k = x (t+1+k) (-1)) :
        ∀ k, k < n+1 → prepend (x t (-1)) u k = x (t+k) (-1) := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        rw [show t+(k+1) = t+1+k by omega]
        exact p _ (by omega)
    cases w : x t (-1) with
    | false =>
      obtain ⟨ne,ok'⟩ := d.1 w
      obtain ⟨u,mem,p⟩ := ih q.tail ok'
      refine ⟨_,?_,cons u p⟩
      rw [cover,w,ite_eq_right ne]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨u,mem,rfl⟩))
    | true =>
      obtain ⟨u,mem,p⟩ := ih q.tail (d.2 w)
      refine ⟨_,?_,cons u p⟩
      rw [cover,w]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u,mem,rfl⟩))


private def centre (c : Bool) (u : Nat → Bool) : Nat → Bool
  | 0 => c
  | k+1 => if centre c u k then !u k else true

private def rebuild (c : Bool) (u : Nat → Bool) : Nat → Nat → Bool
  | 0,t => u t
  | 1,t => xor (u (t+1)) (u t || centre c u t)
  | i+2,t => xor (rebuild c u (i+1) (t+1)) (rebuild c u (i+1) t || rebuild c u i t)

private theorem rebuild_agrees {x : History} (law : Law x) {n : Nat} (q : Quiet x 0 n)
    {u : Nat → Bool} (trace : ∀ k, k < n → u k = x k (-1)) :
    ∀ i t, i+t < n → rebuild (x 0 0) u i t = left x t i := by
  have h0 (k : Nat) (hk : k ≤ n) : centre (x 0 0) u k = x k 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have now := q k (by omega)
      rw [Nat.zero_add] at now
      rw [centre,ih (by omega),trace k (by omega)]
      simpa [left,cstep] using cstep_left law k now
  have base (k : Nat) (hk : k < n) : u k = left x k 0 := by
    simpa [left] using trace k hk
  intro i
  induction i using Nat.strongRecOn with
  | ind i step =>
  match i with
  | 0 =>
    intro t lt
    exact base t (by omega)
  | 1 =>
    intro t lt
    rw [rebuild,base _ (by omega),base _ (by omega),h0 _ (by omega),←lstep_left law t]
    exact (rule_left _ _ _).symm
  | i+2 =>
    have ih := step i (by omega)
    have jh := step (i+1) (by omega)
    intro t lt
    rw [rebuild,jh _ (by omega),jh _ (by omega),ih _ (by omega),←lstep_left law t]
    exact (rule_left _ _ _).symm

/-- Western words of length w that admit at least one east keeping
the centre free of 00 for w steps. -/
def survivors (w : Nat) (c : Bool) : List (List Bool) :=
  (allLists w).filter fun b => !check (swin (pad b) c 0 w)

theorem survivors_iff (w : Nat) (c : Bool) (b : List Bool) :
    b ∈ survivors w c ↔ b.length = w ∧
      ∃ x : History, Law x ∧ left x 0 = pad b ∧ x 0 0 = c ∧ Quiet x 0 w := by
  rw [survivors,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,Ne,←forces_iff_check]
  constructor
  · rintro ⟨mem,nf⟩
    refine ⟨length_of_mem_allLists w _ mem,?_⟩
    apply Classical.byContradiction
    exact fun no => nf (fun x law hl hc q => no ⟨x,law,hl,hc,q⟩)
  rintro ⟨len,x,law,hl,hc,q⟩
  exact ⟨len ▸ mem_allLists b,fun f => f x law hl hc q⟩

private theorem all_nodup (n : Nat) : (allLists n).Nodup := by
  induction n with
  | zero => simp [allLists]
  | succ n ih =>
    rw [allLists,List.nodup_append]
    refine ⟨nodup_map_of_inj _ ih ?_,nodup_map_of_inj _ ih ?_,?_⟩
    · simp
    · simp
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem survivors_nodup (w : Nat) (c : Bool) : (survivors w c).Nodup :=
  List.Pairwise.filter _ (all_nodup w)

private theorem survivors_cover (w : Nat) (c : Bool) :
    (survivors w c).length ≤ (cover w (start c)).length := by
  let back := fun u => (List.range w).map (fun i => rebuild c u i 0)
  rw [←List.length_map back]
  apply List.Nodup.length_le_of_subset (survivors_nodup w c)
  intro b mem
  obtain ⟨len,x,law,hl,hc,q⟩ := (survivors_iff _ _ _).mp mem
  have ok : Ready x 0 (start c) := by cases c <;> exact hc
  obtain ⟨u,mu,trace⟩ := cover_complete law q ok
  have same := rebuild_agrees law q (u := u) (by simpa using trace)
  refine List.mem_map.mpr ⟨u,mu,?_⟩
  unfold back
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,←hc,same i 0 (by omega),hl]
  simp [pad,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]


private theorem lenB (n : Nat) :
    (cover (n+1) .B).length = (cover n .B).length + (cover n .Z).length := by
  simp [cover,low,high]

private theorem lenZ (n : Nat) :
    (cover (n+1) .Z).length = (cover n .A).length + (cover n .B).length := by
  simp [cover,low,high]

private theorem lenA (n : Nat) :
    (cover (n+1) .A).length = (cover n .B).length + (cover n .AB).length := by
  simp [cover,low,high]

private theorem lenAB (n : Nat) :
    (cover (n+1) .AB).length = (cover n .B).length := by
  simp [cover,high]

private theorem order (n : Nat) :
    (cover n .AB).length ≤ (cover n .A).length ∧
    (cover n .A).length ≤ (cover n .Z).length ∧
    (cover n .Z).length ≤ (cover n .B).length := by
  induction n with
  | zero => simp [cover]
  | succ n ih => rw [lenAB,lenA,lenZ,lenB]; omega

/-- Number of W-traces surviving the single aBa obstruction from black. -/
def tetra : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | n+4 => tetra (n+3) + tetra (n+2) + tetra (n+1) + tetra n

private theorem countB (n : Nat) : (cover n .B).length = tetra n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 =>
    rw [tetra,lenB (n+3),lenZ (n+2),lenA (n+1),lenAB n,
        ih (n+3) (by omega),ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega)]
    omega

/-- Even allowing each western word its *own* east, the number of
surviving western words is at most the four-step recurrence. -/
theorem survivors_le (w : Nat) (c : Bool) : (survivors w c).length ≤ tetra w := by
  apply Nat.le_trans (survivors_cover w c)
  rw [←countB]
  cases c
  · exact (order w).2.2
  · exact Nat.le_refl _

private theorem advance {n : Nat} (j : Nat) (h : 8 * tetra n * 100^n ≤ 9 * 193^n) :
    8 * tetra n * 100^(n+j) ≤ 9 * 193^n * 100^j := by
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem tetra_exp (n : Nat) : 8 * tetra n * 100^n ≤ 9 * 193^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 =>
    have a := advance 1 (ih (n+3) (by omega))
    have b := advance 2 (ih (n+2) (by omega))
    have c := advance 3 (ih (n+1) (by omega))
    have d := advance 4 (ih n (by omega))
    rw [tetra]
    simp only [Nat.mul_add,Nat.add_mul]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] at a b c d ⊢
    omega

/-- Out of all 2^w western words of length w, at most a fraction
(9/8) (193/200)^w survive through w updates. -/
theorem survivors_exp (w : Nat) (c : Bool) :
    8 * (survivors w c).length * 100^w ≤ 9 * 193^w :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (survivors_le w c))) (tetra_exp w)


/-- The w sites immediately west of the centre, read outwards. -/
def westWord (w : Nat) (r : Int → Bool) : List Bool :=
  (List.range w).map (fun i : Nat => r (-1-(i:Int)))

private theorem west_inside (w : Nat) (r : Int → Bool) (i : Nat) (hi : i < w) :
    pad (westWord w r) i = r (-1-(i:Int)) := by
  simp [pad,westWord,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

private theorem west_pad {r : Int → Bool} {w : Nat}
    (off : ∀ p, p < -(w:Int) → r p = false) :
    pad (westWord w r) = left (evol r) 0 := by
  funext i
  show pad (westWord w r) i = r (-1-(i:Int))
  by_cases hi : i < w
  · exact west_inside w _ _ hi
  · have len : (westWord w r).length ≤ i := by simp [westWord]; omega
    rw [off _ (by omega)]
    simp [pad,List.getD_eq_getElem?_getD,List.getElem?_eq_none len]

private theorem word_mem {w : Nat} {r : Int → Bool} {c : Bool}
    (off : ∀ p, p < -(w:Int) → r p = false) (hc : r 0 = c) (q : Quiet (evol r) 0 w) :
    westWord w r ∈ survivors w c :=
  (survivors_iff _ _ _).mpr ⟨by simp [westWord],_,law_evol r,(west_pad off).symm,hc,q⟩

/-- The white padding in survivors is harmless. Even an infinite west
has to supply a word in this same list to stay quiet through w steps. -/
theorem survivors_window (w : Nat) (r : Int → Bool) (q : Quiet (evol r) 0 w) :
    westWord w r ∈ survivors w (r 0) := by
  let z := fun p : Int => if p < -(w:Int) then false else r p
  have same (t : Nat) (ht : t ≤ w) : evol z t 0 = evol r t 0 :=
    Rule30LightCone.evol_window fun p hp _ => ite_eq_right (by omega)
  have word : westWord w z = westWord w r :=
    List.map_congr_left fun i hi => ite_eq_right (by have := List.mem_range.mp hi; omega)
  rw [←word]
  apply word_mem (fun p hp => ite_eq_left hp) (ite_eq_right (by omega))
  intro k hk
  rw [same _ (by omega),same _ (by omega)]
  exact q k hk

/-- Every fixed east supplies distinct surviving western words,
giving a matching-direction lower bound by Fibonacci numbers. -/
theorem survivors_ge (w : Nat) (c : Bool) :
    fib (w + if c then 2 else 1) ≤ (survivors w c).length := by
  let R := fun _ : Int => false
  rw [←quietStarts_length R w c,← List.length_map (westWord w)]
  have inject : ((quietStarts R w c).map (westWord w)).Nodup := by
    apply nodup_map_of_inj _ (quietStarts_nodup _ _ _)
    intro r hr z hz e
    obtain ⟨a,b,_⟩ := (mem_quietStarts _ _ _ _).mp hr
    obtain ⟨u,v,_⟩ := (mem_quietStarts _ _ _ _).mp hz
    funext p
    by_cases h : 1 ≤ p
    · exact (a.1 _ h).trans (u.1 _ h).symm
    by_cases k : p = 0
    · subst p; exact b.trans v.symm
    have f := congrFun ((west_pad a.2).symm.trans ((congrArg pad e).trans (west_pad u.2))) (-1-p).toNat
    unfold left at f
    rw [show -1 - ((-1-p).toNat:Int) = p by omega] at f
    exact f
  apply List.Nodup.length_le_of_subset inject
  intro word hm
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,b,q⟩ := (mem_quietStarts _ _ _ _).mp mem
  exact word_mem a.2 b q

end Ruliology.CellularAutomata.Rule30EventWords.West

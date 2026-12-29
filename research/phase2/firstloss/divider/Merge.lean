module
public import Across

/-! Locate the reset when two dates first agree across the strip. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30AgedLeftDiagonals Rule30RelaxedWindows Rule30RecurrentStrip
open Rule30RootedWhiteReturns (Column)
set_option autoImplicit false

variable {d : Nat → Column} {b c s t i j n : Nat}

abbrev Reg := Bool × Bool
def reg (d : Nat → Column) (s j : Nat) : Reg := (d j s, d j s || d (j+1) s)
def undo (bit : Bool) (p : Reg) : Reg := (xor bit p.2, xor bit p.2 || p.1)

theorem reg_step (hd : Recurrence d) (j s : Nat) :
    reg d s j = undo (d (j+2) (s+1)) (reg d s (j+1)) := by
  rw [hd.2.2]
  simp [reg,undo]

private def sides (u v p q : Reg) : Prop := (p=u ∧ q=v) ∨ (p=v ∧ q=u)
private def stage (r : Nat) (p q : Reg) : Prop :=
  if r=0 then sides (false,false) (true,true) p q
  else if r=1 then sides (true,true) (false,true) p q
  else sides (false,true) (false,false) p q

private theorem transducer (n : Nat) (p q : Reg) (m : stage (n%3) p q) :
    stage ((n+1)%3) (undo true p) (undo true q) ∧
    (undo false p = undo false q ↔ n%3=1) ∧
    (n%3 ≠ 1 → stage 0 (undo false p) (undo false q)) ∧
    undo true p ≠ undo true q := by
  have eq : (n+1)%3 = (n%3+1)%3 := by omega
  rw [eq]
  generalize h : n%3=r at m ⊢
  have lt : r<3 := by omega
  clear h
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with e|e|e <;> subst r <;>
    simp [stage,sides] at m <;> rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [undo,stage,sides]

private def State (d : Nat → Column) (s t j c : Nat) : Prop :=
  reg d s j = reg d t j ∨ ∃ n, j+2+n ≤ c ∧ d (j+2+n) (s+1) = false ∧
    (∀ i, i < n → d (j+2+i) (s+1) = true) ∧ stage (n%3) (reg d s j) (reg d t j)

private theorem scan (hd : Recurrence d) (wc : d c (s+1) = false)
    (eq : Quiet d b c (s+1) (t+1)) (lo : b ≤ j+2) (hi : j+2 ≤ c) :
    State d s t j c := by
  suffices aux : ∀ k j, b ≤ j+2 → j+2+k=c → State d s t j c by
    exact aux (c-j-2) j lo (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ e
    have w : j+2=c := by omega
    have twin (u) (z : d c (u+1) = false) : reg d u j = (d j u,d j u) := by
      have g := hd.2.2 j u
      rw [w,z] at g
      unfold reg
      revert g;cases d j u <;> cases d (j+1) u <;> cases d c u <;> decide
    unfold State
    by_cases dif : reg d s j = reg d t j
    · exact Or.inl dif
    right
    refine ⟨0,by omega,by rw [Nat.add_zero,w];exact wc,fun i hi => by omega,?_⟩
    rw [twin s wc,twin t ((eq c (by omega) (by omega)).symm.trans wc)] at dif ⊢
    revert dif;cases d j s <;> cases d j t <;> simp [stage,sides]
  | succ k ih =>
    intro j lj e
    unfold State
    rw [reg_step hd j s,reg_step hd j t,←eq (j+2) lj (by omega)]
    rcases ih (j+1) (by omega) (by omega) with same|⟨n,fit,w,ones,h⟩
    · exact .inl (by rw [same])
    obtain ⟨on,off,nz,_⟩ := transducer _ _ _ h
    cases val : d (j+2) (s+1) with
    | false =>
      by_cases r : n%3=1
      · exact .inl (off.mpr r)
      exact .inr ⟨0,by omega,val,fun i hi => by omega,nz r⟩
    | true =>
      refine .inr ⟨n+1,by omega,by rw [show j+2+(n+1)=j+1+2+n by omega];exact w,?_,on⟩
      intro i hi
      cases i with
      | zero => exact val
      | succ i => rw [show j+2+(i+1)=j+1+2+i by omega];exact ones i (by omega)

/-- At an incoming discrepancy w with two matching cells immediately west,
if the next rows agree from w through a permanent white, a reset starts
at w+1 on the very next row. This does not assume recurrence in time. -/
theorem merger_site (hd : Recurrence d) (wc : White d c)
    (room : i+2 ≤ c) (eq : Quiet d (i+2) c (s+1) (t+1))
    (l : d i s = d i t) (m : d (i+1) s = d (i+1) t) (r : d (i+2) s ≠ d (i+2) t) :
    ∃ n, i+3+1+n ≤ c ∧ Reset (fun j => d j (s+1)) (i+3) n := by
  have margin : i+4 ≤ c := by
    by_cases end0 : c=i+2
    · subst c; rw [wc,wc] at r; contradiction
    by_cases end1 : c=i+3
    · subst c
      have twin (u) : d (i+1) u = d (i+2) u := by
        have g := hd.2.2 (i+1) u
        rw [wc,wc] at g
        revert g;cases d (i+1) u <;> cases d (i+2) u <;> decide
      exact (r ((twin s).symm.trans (m.trans (twin t)))).elim
    omega
  have before : reg d s (i+1) = reg d t (i+1) := by
    have v := eq (i+2) (by omega) room
    rw [hd.2.2,hd.2.2,l,m] at v
    refine Prod.ext m ?_
    simpa only [reg,m] using (Bool.xor_right_inj.mp v)
  have after : reg d s (i+2) ≠ reg d t (i+2) := fun h => r (congrArg Prod.fst h)
  rcases scan hd (wc s.succ) eq (j:=i+2) (by omega) margin with same|⟨n,fit,z,ones,H⟩
  · contradiction
  obtain ⟨_,off,_,on⟩ := transducer _ _ _ H
  rw [reg_step hd (i+1) s,reg_step hd (i+1) t,←eq (i+3) (by omega) (by omega)] at before
  cases bit : d (i+3) (s+1) with
  | false =>
    rw [bit] at before
    exact ⟨n,fit,off.mp before,bit,ones,z⟩
  | true => rw [bit] at before; exact (on before).elim

private theorem first_site (prev : ¬ Quiet d b c s t) :
    ∃ w, b ≤ w ∧ w ≤ c ∧ d w s ≠ d w t ∧ ∀ j, b ≤ j → j < w → d j s = d j t := by
  induction c with
  | zero =>
    have le : b ≤ 0 := by
      by_cases hb : b ≤ 0
      · exact hb
      exact (prev fun j lo hi => by omega).elim
    exact ⟨0,le,by omega,fun eq => prev (fun j lo hi => by rw [show j=0 by omega];exact eq),
      fun j lo hi => by omega⟩
  | succ c ih =>
    by_cases h : Quiet d b c s t
    · have le : b ≤ c+1 := by
        by_cases hb : b ≤ c+1
        · exact hb
        exact (prev fun j lo hi => by omega).elim
      refine ⟨c+1,le,by omega,?_,fun j lo hi => h _ lo (by omega)⟩
      intro eq
      apply prev
      intro j lo hi
      by_cases e : j=c+1
      · rw [e];exact eq
      · exact h j lo (by omega)
    obtain ⟨j,l,r,f,q⟩ := ih h
    exact ⟨j,l,by omega,f,q⟩

/-- In the second white interval, if the pair starts agreeing throughout,
BOTH dates have a reset. Its western endpoint is one step east of the
westernmost previous difference. -/
theorem first_quiet (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t)
    (eq : Quiet d b c (s+1) (t+1)) (prev : ¬Quiet d b c s t) :
    ∃ w n, b+3 ≤ w ∧ w+1+1+n ≤ c ∧ d w s ≠ d w t ∧
      (∀ j, b ≤ j → j < w → d j s = d j t) ∧
      Reset (fun j => d j (s+1)) (w+1) n ∧ Reset (fun j => d j (t+1)) (w+1) n := by
  obtain ⟨gap,black⟩ := geometry hd clocks wb wc bc lt ne
  have one : d (b+1) s = d (b+1) t := by
    have a := eq (b+3) (by omega) (by omega)
    rw [hd.2.2 (b+1), hd.2.2 (b+1), black, black] at a
    simpa using a
  obtain ⟨w,lo,hi,diff,earlier⟩ := first_site prev
  have l : b+3 ≤ w := by
    by_cases a : w=b
    · rw [a,wb,wb] at diff;contradiction
    by_cases a : w=b+1
    · rw [a] at diff;contradiction
    by_cases a : w=b+2
    · rw [a,black,black] at diff;contradiction
    omega
  obtain ⟨n,fit,H⟩ := merger_site (i:=w-2) (s:=s) (t:=t) hd wc (by omega)
    (fun j u v => eq j (by omega) v) (earlier _ (by omega) (by omega))
    (earlier _ (by omega) (by omega)) (by rw [show w-2+2=w by omega]; exact diff)
  rw [show w-2+3=w+1 by omega] at fit H
  refine ⟨w,n,l,fit,diff,earlier,H,H.1,?_,?_,?_⟩
  · exact (eq _ (by omega) (by omega)).symm.trans H.2.1
  · intro j hj;exact (eq _ (by omega) (by omega)).symm.trans (H.2.2.1 j hj)
  · exact (eq _ (by omega) fit).symm.trans H.2.2.2

/-- A quiet observation without a reset cannot be the first quiet one. -/
theorem quiet_back (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t)
    (eq : Quiet d b c (s+1) (t+1)) (miss : ¬Catch d (b+4) c (s+1)) :
    Quiet d b c s t := by
  apply Classical.byContradiction
  intro prev
  obtain ⟨w,n,lo,fit,_,_,reset,_⟩ := first_quiet hd clocks wb wc bc lt ne eq prev
  exact miss ⟨w+1,n,by omega,fit,reset⟩

/-- The closing source alone detects whole-interval equality.
For an odd width the extra position is the other white boundary. -/
theorem quiet_iff (hd : Recurrence d) (wb : White d b) (wc : White d c)
    (bc : b < c) (s t : Nat) :
    Quiet d b c s t ↔ Same (source d c s) (source d c t) ((c-b)/2) := by
  constructor
  · intro eq same lt
    apply Classical.byContradiction
    intro bad
    have h : ¬ Same (source d c s) (source d c t) (same+1) :=
      fun yes => bad (yes same (by omega))
    have least (n) (hn : n ≤ (c-b)/2) :
        Same (source d c s) (source d c t) n := by
      induction n with
      | zero => intro j hj;omega
      | succ n ih =>
        have prev := ih (by omega)
        intro j hj
        by_cases e : j=n
        · subst j
          apply Classical.byContradiction
          intro ne
          have diff := (nearest hd wc (h:=n) (by omega) (s:=s) (t:=t) ⟨prev,ne⟩).1
          exact diff (eq _ (by omega) (by omega))
        · exact prev _ (by omega)
    exact h (least _ (by omega))
  · intro same j lo hi
    by_cases l : b=j
    · subst j; rw [wb,wb]
    have v := row_eq same (c-j) (by omega)
    rw [read_source hd wc _ _ (by omega),read_source hd wc _ _ (by omega),
      show c-(c-j)=j by omega] at v
    exact v

/-- A pulse and floor(g/2) holds announce a common reset one tick
after the pulse. The assumption to the west can be supplied by any
first loss, at any exponent. -/
theorem both_from_source (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t)
    (pulseNow : d (c-1) s ≠ d (c-1) t)
    (silent : Same (source d c (s+1)) (source d c (t+1)) ((c-b)/2)) :
    ∃ j n, b+4 ≤ j ∧ j+1+n ≤ c ∧
      Reset (fun l => d l (s+1)) j n ∧ Reset (fun l => d l (t+1)) j n := by
  have eq := (quiet_iff hd wb wc bc _ _).mpr silent
  have pre : ¬Quiet d b c s t := fun h => pulseNow (h _ (by omega) (by omega))
  obtain ⟨w,n,lo,fit,_,_,r,r'⟩ := first_quiet hd clocks wb wc bc lt ne eq pre
  exact ⟨w+1,n,by omega,fit,r,r'⟩

theorem first_loss_common {a e : Nat} (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (pulseNow : d (c-1) s ≠ d (c-1) (s+2^e))
    (silent : Same (source d c (s+1)) (source d c (s+1+2^e)) ((c-b)/2)) :
    Catch d b c (s+1) ∧ Catch d b c (s+1+2^e) := by
  have ne : d (a+1) s ≠ d (a+1) (s+2^e) := by
    rw [loss.flip];cases d (a+1) s <;> decide
  have lt : a+1<b := by
    have room := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1
    omega
  rw [show s+1+2^e=s+2^e+1 by omega] at silent ⊢
  obtain ⟨j,n,lo,hi,r,r'⟩ := both_from_source hd clocks ab.2.1 bc.2.1 bc.1 lt ne pulseNow silent
  exact ⟨⟨j,n,by omega,hi,r⟩,⟨j,n,by omega,hi,r'⟩⟩


/-! The common part may stop anywhere. The incoming pulse distinguishes
the two histories at c−1. The outgoing register detects a reset exactly. -/

private theorem length_eq {r : Bits} {l m j : Nat}
    (x : r (j+l) = false) (u : ∀ i, i < l → r (j+i) = true)
    (y : r (j+m) = false) (v : ∀ i, i < m → r (j+i) = true) : l=m := by
  rcases Nat.lt_trichotomy l m with lt|same|gt
  · have z := v _ lt;rw [x] at z;contradiction
  · exact same
  · have z := u _ gt;rw [y] at z;contradiction

private theorem local_scan (hd : Recurrence d) (wc : d c (s+1) = false)
    (incoming : d (c-2) s ≠ d (c-2) t) (eq : Quiet d b c (s+1) (t+1))
    (lo : b ≤ j+2) (hi : j+2 ≤ c) :
    reg d s j = reg d t j ↔ Catch d (j+2) c (s+1) := by
  suffices aux : ∀ k j, b ≤ j+2 → j+2+k=c →
      (reg d s j = reg d t j ↔ Catch d (j+2) c (s+1)) by
    exact aux (c-j-2) j lo (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ fit
    constructor
    · intro same
      have eq' : d j s = d j t := congrArg Prod.fst same
      rw [show j=c-2 by omega] at eq'
      contradiction
    · rintro ⟨a,l,x,y,_⟩;omega
  | succ k ih =>
    intro j lj fit
    have rest := ih (j+1) (by omega) (by omega)
    rw [reg_step hd j s,reg_step hd j t,←eq (j+2) lj (by omega)]
    by_cases same : reg d s (j+1) = reg d t (j+1)
    · obtain ⟨u,l,lu,hi,h⟩ := rest.mp same
      exact ⟨fun _ => ⟨u,l,by omega,hi,h⟩,fun _ => by rw [same]⟩
    rcases scan hd wc eq (j:=j+1) (by omega) (by omega) with v|⟨m,l,z,ones,h⟩
    · contradiction
    obtain ⟨_,off,_,on⟩ := transducer _ _ _ h
    constructor
    · intro out
      cases bit : d (j+2) (s+1) with
      | true => rw [bit] at out;contradiction
      | false =>
        rw [bit] at out
        exact ⟨j+2,m,by omega,l,off.mp out,bit,ones,z⟩
    · rintro ⟨u,n,lower,upper,H⟩
      by_cases e : u=j+2
      · subst u
        obtain ⟨res,zero,body,last⟩ := H
        have len := length_eq (r:=fun i => d i (s+1)) (j:=j+1+2) z ones last body
        change d (j+2) (s+1) = false at zero;rw [zero];exact off.mpr (len.symm ▸ res)
      · exact (same (rest.mpr ⟨u,n,by omega,upper,H⟩)).elim

private theorem flip_two (hd : Recurrence d) (wc : White d c) (fit : 2 ≤ c)
    (inc : d (c-1) s ≠ d (c-1) t) : d (c-2) s ≠ d (c-2) t := by
  have twin (u) : d (c-2) u = d (c-1) u := by
    have g := hd.2.2 (c-2) u
    rw [show c-2+2=c by omega,show c-2+1=c-1 by omega,wc,wc] at g
    revert g;cases d (c-2) u <;> cases d (c-1) u <;> decide
  rw [twin,twin];exact inc

private theorem suffix (hd : Recurrence d) (wc : White d c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d b c (s+1) (t+1))
    (lo : b ≤ j+2) (hi : j+2 ≤ c) :
    reg d s j = reg d t j ↔ Catch d (j+2) c (s+1) :=
  local_scan hd (wc _) (flip_two hd wc (by omega) incoming) eq lo hi

/-- For an incoming difference and a common child suffix: a reset exists
iff the two old two-bit registers agree. On detection the same word occurs
on both phases, because every child cell used in it agrees. -/
theorem suffix_iff (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1)) :
    reg d s j = reg d t j ↔
      Catch d (j+2) c (s+1) ∧ Catch d (j+2) c (t+1) := by
  have now := suffix hd wc incoming eq (Nat.le_refl _) fit
  have flip : Quiet d (j+2) c (t+1) (s+1) := fun k x y => (eq k x y).symm
  exact ⟨fun e => ⟨now.mp e,(suffix hd wc (Ne.symm incoming) flip (Nat.le_refl _) fit).mp e.symm⟩,
    fun e => now.mpr e.1⟩

/-- In the dry case the old agreement bits are determined by the common
row alone. Count black cells east from j+2 until the first white. -/
theorem dry_profile (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1))
    (dry : ¬Catch d (j+2) c (s+1)) :
    ∃ n, j+2+n ≤ c ∧ d (j+2+n) (s+1) = false ∧
      (∀ k, k < n → d (j+2+k) (s+1) = true) ∧
      (d j s = d j t ↔ n%3=2) ∧ (n%3=2 → d j s = false ∧ d j t = false) := by
  rcases scan hd (wc s.succ) eq (Nat.le_refl _) fit with same|⟨n,l,z,ones,h⟩
  · exact (dry ((suffix_iff hd wc fit incoming eq).mp same).1).elim
  refine ⟨n,l,z,ones,?_⟩
  change ((reg d s j).1 = (reg d t j).1 ↔ n%3=2) ∧
    (n%3=2 → (reg d s j).1 = false ∧ (reg d t j).1 = false)
  generalize hp : reg d s j = p at h ⊢
  generalize hq : reg d t j = q at h ⊢
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with r|r|r <;>
    simp [r,stage,sides] at h <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [r]

/-- A single old shared black suffices to force a shared reset,
even if there are differences elsewhere in the interval. -/
theorem shared_black (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1))
    (x : d j s = true) (y : d j t = true) :
    Catch d (j+2) c (s+1) ∧ Catch d (j+2) c (t+1) :=
  (suffix_iff hd wc fit incoming eq).mp (by simp [reg,x,y])

/-- Each old agreement inside a dry common suffix is followed by two
old differences, provided both positions are in the range tested. -/
theorem spaced (hd : Recurrence d) (wc : White d c) (fit : j+4 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1))
    (dry : ¬Catch d (j+2) c (s+1)) (same : d j s = d j t) :
    d (j+1) s ≠ d (j+1) t ∧ d (j+2) s ≠ d (j+2) t := by
  have one : d (j+1) s ≠ d (j+1) t := by
    intro u
    apply dry
    exact ((suffix_iff hd wc (by omega) incoming eq).mp (by simp [reg,same,u])).1
  refine ⟨one,?_⟩
  intro two
  have current := eq (j+2) (by omega) (by omega)
  rw [hd.2.2,hd.2.2,same,two] at current
  have black : d (j+2) t = true := by
    revert one current
    cases d j t <;> cases d (j+1) s <;> cases d (j+1) t <;> cases d (j+2) t <;> decide
  obtain ⟨⟨u,l,x,y,H⟩,_⟩ := shared_black hd wc fit incoming
    (fun i a b => eq i (by omega) b) (two.trans black) black
  exact dry ⟨u,l,by omega,y,H⟩

theorem previous_iff (hd : Recurrence d) (wb : White d b) (wc : White d c) (bc : b+2 ≤ c)
    (eq : Quiet d b c (s+1) (t+1)) :
    Quiet d b c s t ↔ d (c-1) s = d (c-1) t := by
  constructor
  · intro prev; exact prev _ (by omega) (by omega)
  · intro same
    have h := (quiet_iff hd wb wc (by omega) _ _).mp eq
    apply (quiet_iff hd wb wc (by omega) _ _).mpr
    intro i hi
    cases i with
    | zero => exact same
    | succ i =>
      have v := h i (by omega)
      unfold source at v ⊢
      rwa [show s+1+i=s+(i+1) by omega,show t+1+i=t+(i+1) by omega] at v

/-- The reset found one cell east of w is the easternmost one. -/
theorem last_reset (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1))
    (diff : d j s ≠ d j t) : ¬ Catch d (j+2) c (s+1) := by
  intro yes
  exact diff (congrArg Prod.fst ((suffix hd wc incoming eq (Nat.le_refl _) fit).mpr yes))

/-- It is enough for the two incoming readings to coincide up to
the fourth wheel after b. They may still differ at b+1 and b+3. -/
theorem partial_common (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b<c) (lt : i<b) (ne : d i s ≠ d i t)
    (incoming : d (c-1) s ≠ d (c-1) t)
    (h : Same (source d c (s+1)) (source d c (t+1)) ((c-b-3)/2)) :
    Catch d (b+4) c (s+1) ∧ Catch d (b+4) c (t+1) := by
  obtain ⟨width,black⟩ := geometry hd clocks wb wc bc lt ne
  apply shared_black hd wc (by omega) incoming _ (black s) (black t)
  intro j lo hi
  have x := row_eq h (c-j) (by omega)
  rw [read_source hd wc _ _ (by omega),read_source hd wc _ _ (by omega),
      show c-(c-j)=j by omega] at x
  exact x


/-- A scan can merge only on a shared old black cell. If the register
is equal on a shared old white, equality continues one place east. -/
private theorem old_black_somewhere (hd : Recurrence d)
    (incoming : d (c-2) s ≠ d (c-2) t) (eq : Quiet d b c (s+1) (t+1))
    (fit : j+2 ≤ c) (lo : b ≤ j+2) (same : reg d s j = reg d t j) :
    ∃ u, j ≤ u ∧ u+2 ≤ c ∧ d u s = true ∧ d u t = true := by
  suffices aux : ∀ k j, j+2+k=c → b ≤ j+2 → reg d s j = reg d t j →
      ∃ u, j ≤ u ∧ u+2 ≤ c ∧ d u s = true ∧ d u t = true by
    exact aux (c-j-2) j (by omega) lo same
  intro k
  induction k with
  | zero =>
    intro j bound _ h
    have a : d j s = d j t := congrArg Prod.fst h
    rw [show j=c-2 by omega] at a
    contradiction
  | succ k ih =>
    intro j bound low h
    have a : d j s = d j t := congrArg Prod.fst h
    cases col : d j s with
    | true => exact ⟨j,by omega,by omega,col,a.symm.trans col⟩
    | false =>
      have f : d (j+1) s = d (j+1) t := by
        simpa [reg,←a,col] using congrArg Prod.snd h
      have g := eq _ low (by omega)
      rw [hd.2.2,hd.2.2,a] at g
      have same' : reg d s (j+1) = reg d t (j+1) :=
        Prod.ext f (Bool.xor_right_inj.mp g)
      obtain ⟨u,l,w,x,y⟩ := ih (j+1) (by omega) (by omega) same'
      exact ⟨u,by omega,w,x,y⟩

/-- Only the shared child segment, its last white bit and a differing
parent two places back are needed. The white need not be permanent. -/
theorem local_overlap_iff (hd : Recurrence d) (wc : d c (s+1) = false) (fit : j+2 ≤ c)
    (incoming : d (c-2) s ≠ d (c-2) t) (eq : Quiet d (j+2) c (s+1) (t+1)) :
    Catch d (j+2) c (s+1) ↔
    ∃ u, j ≤ u ∧ u+2 ≤ c ∧ d u s = true ∧ d u t = true := by
  constructor
  · intro catchHere
    exact old_black_somewhere hd incoming eq fit (Nat.le_refl _)
      ((local_scan hd wc incoming eq (Nat.le_refl _) fit).mpr catchHere)
  · rintro ⟨u,lo,hi,x,y⟩
    have regEq : reg d s u = reg d t u := by simp [reg,x,y]
    obtain ⟨v,n,l,h,r⟩ := (local_scan hd wc incoming eq (j:=u) (by omega) hi).mp regEq
    exact ⟨v,n,by omega,h,r⟩

/-- Equivalence on every suffix at once. Hence the easternmost shared old
black lies exactly two wheels west of the easternmost reset start. -/
theorem shared_black_iff (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1)) :
    Catch d (j+2) c (s+1) ↔
    ∃ u, j ≤ u ∧ u+2 ≤ c ∧ d u s = true ∧ d u t = true :=
  local_overlap_iff hd (wc _) fit (flip_two hd wc (by omega) incoming) eq

theorem rightmost_reset (hd : Recurrence d) (wc : White d c) (fit : j+2 ≤ c)
    (incoming : d (c-1) s ≠ d (c-1) t) (eq : Quiet d (j+2) c (s+1) (t+1))
    (both : d j s = true ∧ d j t = true)
    (last : ∀ i, j < i → i+2 ≤ c → ¬(d i s = true ∧ d i t = true)) :
    ¬Catch d (j+3) c (s+1) ∧
    ∃ n, j+2+1+n ≤ c ∧ Reset (fun l => d l (s+1)) (j+2) n ∧
                          Reset (fun l => d l (t+1)) (j+2) n := by
  have none : ¬Catch d (j+3) c (s+1) := by
    rintro ⟨k,n,l,h,r⟩
    obtain ⟨i,ll,hh,bits⟩ := (shared_black_iff (j:=j+1) hd wc (by omega)
      incoming (fun i a b => eq i (by omega) b)).mp ⟨k,n,l,h,r⟩
    exact last i ll hh bits
  obtain ⟨⟨k,n,l,h,r⟩,_⟩ := shared_black hd wc fit incoming eq both.1 both.2
  have same : k=j+2 := by
    apply Classical.byContradiction
    intro ne
    exact none ⟨k,n,by omega,h,r⟩
  subst k
  exact ⟨none,n,h,r,r.1,(eq _ (by omega) (by omega)).symm.trans r.2.1,fun i hi =>
    (eq _ (by omega) (by omega)).symm.trans (r.2.2.1 i hi),(eq _ (by omega) h).symm.trans r.2.2.2⟩

end Ruliology.CellularAutomata.Rule30WhiteMasks

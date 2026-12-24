module

public import BallotReturns
public import Codebook
public import Ruliology.CellularAutomata.Rule30TemporalPairs

/-! The first possible uniform duration cap for an aperiodic column with bounded
lead is six. The example uses a different initial row, with no leftmost black. -/
@[expose] public section
namespace Ruliology.CellularAutomata.BallotReturns
open Rule30Jen Rule30Prize Rule30Realization LeadReturns Rule30LeftAntiPeriod
open Rule30TemporalPairs Rule30TemporalPairs.BallotCodes

private theorem four {d : Walk} (s : Slow d) (a : Nat)
    (h2 : d (a+2) ≤ d a ∨ d a+2 ≤ d (a+2)) (h4 : d a+2 ≤ d (a+4)) :
    Out d a 4 ∨ Back (flip d) (a+4) 4 := by
  have u := s a
  have v := s (a+1)
  have w := s (a+2)
  have z := s (a+3)
  rw [show a+1+1=a+2 by omega] at v
  rw [show a+2+1=a+3 by omega] at w
  rw [show a+3+1=a+4 by omega] at z
  rcases h2 with h|h
  · refine .inr ⟨by omega,?_⟩
    intro i l r
    have e : i = a ∨ i = a+1 ∨ i = a+2 ∨ i = a+3 := by omega
    unfold flip
    rcases e with e|e|e|e <;> subst i <;> omega
  · left
    intro i l r
    have e : i = a+1 ∨ i = a+2 ∨ i = a+3 ∨ i = a+4 := by omega
    rcases e with e|e|e|e <;> subst i <;> omega

private theorem quiet {d : Walk} {T : Nat} (s : Slow d) (n : ¬ Long d T 4)
    (C : Int) (bd : ∀ i, T ≤ i → d i ≤ C) :
    ∃ t, ∀ a, t ≤ a → ¬ (Out d a 4 ∨ Back (flip d) (a+4) 4) := by
  apply Classical.byContradiction
  intro q
  have w : Wins d 4 := by
    intro t
    apply Classical.byContradiction
    intro h
    exact q ⟨t,fun a l r => h ⟨a,l,r⟩⟩
  obtain ⟨i,l,u⟩ := high s (by decide) n w C
  exact Int.not_lt.mpr (bd i l) u

/-- A cap of four forces a balanced clock if the lead stays bounded. -/
theorem four_lock (f : Nat → Bool) {T C : Nat} (bd : ∀ t, T ≤ t → (lead f t).natAbs ≤ C)
    (n : ¬ Long (lead f) T 4) :
    ∃ S, (∀ t, S ≤ t → f (t+4) = f t) ∧ HalfDensity f := by
  have s := slow_lead f
  obtain ⟨u,p⟩ := quiet s n C (fun i l => by have := bd i l; omega)
  obtain ⟨v,q⟩ := quiet s.neg (T:=T) (fun h => n (opposite h)) C
    (fun i l => by have := bd i l; unfold flip; omega)
  refine ⟨u+v, (locked_iff f _ _ (by decide)).mp ?_⟩
  intro a l
  rcases Int.lt_trichotomy (lead f a) (lead f (a+4)) with e|e|e
  · exact False.elim (p a (by omega) (four s a (by unfold lead; omega)
      (by unfold lead at *; omega)))
  · exact e.symm
  · exact False.elim (q a (by omega) (four s.neg a (by unfold flip lead; omega)
      (by unfold lead at e; unfold flip lead; omega)))

def Quads (f : Nat → Bool) (A : Nat) : Prop := ∀ k : Nat,
  f (A+4*k+1) = !f (A+4*k) ∧ f (A+4*k+2) = !f (A+4*k) ∧ f (A+4*k+3) = f (A+4*k)

private theorem levels {f A} (q : Quads f A) (k : Nat) :
    lead f (A+4*k) = lead f A ∧ lead f (A+4*k+2) = lead f A ∧
    ((lead f (A+4*k+1) = lead f A+1 ∧ lead f (A+4*k+3) = lead f A-1) ∨
     (lead f (A+4*k+1) = lead f A-1 ∧ lead f (A+4*k+3) = lead f A+1)) := by
  have step (i : Nat) (h : lead f (A+4*i) = lead f A) : lead f (A+4*(i+1)) = lead f A := by
    obtain ⟨u,v,w⟩ := q i
    rw [show A+4*(i+1) = A+4*i+3+1 by omega, lead_succ,
        lead_succ _ (A+4*i+2), lead_succ _ (A+4*i+1), lead_succ _ (A+4*i), h,u,v,w]
    cases f (A+4*i) <;> simp <;> omega
  have h : lead f (A+4*k) = lead f A := by
    induction k with
    | zero => simp
    | succ i ih => exact step i ih
  obtain ⟨u,v,_⟩ := q k
  rw [lead_succ _ (A+4*k+2),lead_succ _ (A+4*k+1),lead_succ _ (A+4*k),h,u,v]
  cases f (A+4*k) <;> simp <;> omega

theorem six {f A} (q : Quads f A) (t : Nat) (l : A ≤ t) :
    (lead f t - lead f A).natAbs ≤ 1 ∧
    ∃ j, t < j ∧ j ≤ t+6 ∧ lead f j = lead f t := by
  let k := (t-A)/4
  have h := levels q k
  have u := levels q (k+1)
  have w : t=A+4*k ∨ t=A+4*k+1 ∨ t=A+4*k+2 ∨ t=A+4*k+3 := by dsimp [k]; omega
  rcases w with e|e|e|e <;> rw [e]
  · exact ⟨by omega,A+4*k+2,by omega,by omega,by omega⟩
  · refine ⟨by omega,?_⟩
    by_cases p : lead f (A+4*(k+1)+1) = lead f (A+4*k+1)
    · exact ⟨A+4*(k+1)+1,by omega,by omega,p⟩
    · exact ⟨A+4*(k+1)+3,by omega,by omega,by omega⟩
  · exact ⟨by omega,A+4*(k+1),by omega,by omega,by omega⟩
  · refine ⟨by omega,?_⟩
    by_cases p : lead f (A+4*(k+1)+1) = lead f (A+4*k+3)
    · exact ⟨A+4*(k+1)+1,by omega,by omega,p⟩
    · exact ⟨A+4*(k+1)+3,by omega,by omega,by omega⟩

/-- A whole-line control matching the seed through any prescribed depth.
S39's enumeration skips every initial row with a periodic column or a left edge. -/
theorem seed_control (n : Nat) :
    ∃ x : Int → Bool, (∀ p, -(n:Int) ≤ p → x p = seed p) ∧
      (∀ t, t ≤ n → evol x t 0 = center t) ∧
      (∀ i, ¬ EventuallyPeriodic (fun t => evol x t i)) ∧
      (∀ L : Int, ∃ j, j<L ∧ x j=true) ∧ Quads (fun t => evol x t 0) (n+1) := by
  let guesses := fun m : Nat => if m%2=0 then enumerated seed (m/2) else boundedRow seed (m/2)
  let bit := fun k => !evol (guesses k) (n+1+4*k) 0
  let c := fun t : Nat =>
    if t ≤ n then center t else
      let i := t-(n+1)
      if i%4=0 ∨ i%4=3 then bit (i/4) else !(bit (i/4))
  have read (k r : Nat) (hr : r < 4) : c (n+1+4*k+r) =
      if r=0 ∨ r=3 then bit k else !(bit k) := by
    dsimp [c]
    rw [ite_eq_right (by omega),show (n+1+4*k+r-(n+1))%4 = r by omega,
        show (n+1+4*k+r-(n+1))/4 = k by omega]
  let x := conf seed c
  have rc : ∀ t, evol x t 0 = c t := (realize seed c).2
  have outside (m : Nat) : x ≠ guesses m := by
    intro eq
    have e := rc (n+1+4*m)
    rw [eq] at e
    have z : c (n+1+4*m) = bit m := read m 0 (by decide)
    rw [z] at e
    simp [bit] at e
  have tail (j : Int) (h : 5 ≤ j) : x j = seed j := (realize seed c).1 j (by omega)
  have early (t : Nat) (h : t ≤ n) : c t = center t := ite_eq_left h
  refine ⟨x,?_,fun t ht => (rc t).trans (early t ht),?_,?_,?_⟩
  · intro p hp
    by_cases h : 1 ≤ p
    · exact (realize seed c).1 p h
    have same : seed = conf seed center := by
      refine unique (fun i hi => ((realize seed center).1 i hi).symm) (fun t => ?_)
      rw [(realize seed center).2 t, evol_seed]; rfl
    have a : x p = lc seed c (-p).toNat 0 := ite_eq_right h
    have b : conf seed center p = lc seed center (-p).toNat 0 := ite_eq_right h
    exact a.trans ((lc_congr seed _ _ (fun t ht => early t (by omega))).trans
      (b.symm.trans (congrFun same p).symm))
  · rintro i ⟨a,p,pos,rep⟩
    obtain ⟨v,b,eq⟩ := described tail i a p pos rep
    obtain ⟨s,hs⟩ := position_onto i
    let m := pack s (pack a (pack p (pack v b)))
    apply outside (2*m)
    simpa [guesses,enumerated,m,unpair_pack,hs] using eq
  · intro L
    apply Classical.byContradiction
    intro no
    have white (q : Int) (hq : q<L) : x q=false := by
      cases e : x q
      · rfl
      · exact (no ⟨q,hq,e⟩).elim
    obtain ⟨m,eq⟩ := described_bounded tail L white
    apply outside (2*m+1)
    simpa [guesses,show (2*m+1)/2=m by omega] using eq
  · intro k
    simp only [rc]
    have z : c (n+1+4*k) = bit k := read k 0 (by decide)
    rw [read k 1 (by decide),read k 2 (by decide),read k 3 (by decide),z]
    simp

theorem sharp (n : Nat) :
    ∃ x : Int → Bool, (∀ p, -(n:Int) ≤ p → x p = seed p) ∧
      (∀ t, t ≤ n → evol x t 0 = center t) ∧
      (∀ i, ¬ EventuallyPeriodic (fun t => evol x t i)) ∧
      (∀ L : Int, ∃ j, j<L ∧ x j=true) ∧
      HalfDensity (fun t => evol x t 0) ∧
      (¬ Long (lead (fun t => evol x t 0)) (n+1) 6) ∧
      (∀ T, Long (lead (fun t => evol x t 0)) T 4) := by
  obtain ⟨x,h,e,p,l,q⟩ := seed_control n
  let f := fun t => evol x t 0
  let C := (lead f (n+1)).natAbs+1
  have bd (t) (ht : n+1 ≤ t) : (lead f t).natAbs ≤ C := by
    have := (six (f:=f) q t ht).1
    unfold C
    omega
  refine ⟨x,h,e,p,l,?_,?_,?_⟩
  · intro k _
    refine ⟨n+1+k*C,fun t ht => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_left k (bd t (by omega))) (by omega)
  · rintro ⟨a,b,u,v,r⟩
    obtain ⟨j,g,w,z⟩ := (six q a u).2
    have := no_earlier r g z.symm
    omega
  · intro T
    apply Classical.byContradiction
    intro fail
    have no : ¬ Long (lead f) (T+n+1) 4 := by
      rintro ⟨a,b,u,v,r⟩
      exact fail ⟨a,b,by omega,v,r⟩
    obtain ⟨t,per,_⟩ := four_lock f (C:=C) (fun i hi => bd i (by omega)) no
    exact p 0 ⟨t,4,by decide,per⟩

/-- The earlier doublet starts a departure and the later one ends an arrival. -/
private theorem doublets {d : Walk} (s : Slow d) {T U a b : Nat}
    (ha : T ≤ a) (la : a+2 ≤ U) (hb : T ≤ b) (lb : b+2 ≤ U)
    (u : d (a+1)=d a+1) (v : d (a+2)=d (a+1)+1)
    (x : d (b+1)=d b-1) (y : d (b+2)=d (b+1)-1) :
    ∃ i j, T ≤ i ∧ i+2 < j ∧ j ≤ U ∧ Excursion d i j := by
  have usePair {g : Walk} (sg : Slow g) {m n : Nat}
      (l : T ≤ m) (r : n+2 ≤ U) (gap : m < n)
      (p : g (m+1)=g m+1) (q : g (m+2)=g (m+1)+1)
      (w : g (n+1)=g n-1) (z : g (n+2)=g (n+1)-1) :
      ∃ i j, T ≤ i ∧ i+2 < j ∧ j ≤ U ∧ Excursion g i j := by
    have o : Out g m 2 := by
      intro i a b
      have e : i=m+1 ∨ i=m+2 := by omega
      rcases e with e|e <;> subst i <;> omega
    have h : Back g (n+2) 2 := by
      refine ⟨by omega,?_⟩
      intro i a b
      have e : i=n ∨ i=n+1 := by omega
      rcases e with e|e <;> subst i <;> omega
    rcases link sg (by decide) o h (by omega) with ⟨j,c,d',e⟩|⟨i,c,d',e⟩
    · exact ⟨m,j,l,c,by omega,e.exc⟩
    · exact ⟨i,n+2,by omega,d',r,e.exc⟩
  rcases Nat.lt_trichotomy a b with h|h|h
  · exact usePair s ha lb h u v x y
  · subst a; omega
  · obtain ⟨i,j,g,r,k,e⟩ := usePair s.neg hb la h (by unfold flip; omega)
      (by unfold flip; omega) (by unfold flip; omega) (by unfold flip; omega)
    have e' := negate e
    rw [show flip (flip d) = d by funext t; simp [flip]] at e'
    exact ⟨i,j,g,r,k,e'⟩

/-- Single-seed result with a deadline. The site may depend on T. -/
theorem five_by (T : Nat) :
    ∃ k : Fin 5, ∃ i j, T ≤ i ∧ i+2 < j ∧ j ≤ 2*T+115 ∧
      Excursion (lead (fun t => cell t k.val)) i j := by
  obtain ⟨k,h⟩ := repeats_at_left_edge (x:=seed) (lo:=0) rfl
    (fun p hp => by simp [seed]; omega) T
  simp only [Int.zero_add, evol_seed] at h
  obtain ⟨a,g,l,u,v⟩ := h true
  obtain ⟨b,r,m,x,y⟩ := h false
  refine ⟨k,doublets (slow_lead _) g (by omega) r (by omega) ?_ ?_ ?_ ?_⟩
  · rw [lead_succ]; simp [u]
  · rw [lead_succ _ (a+1)]; simp [v]
  · rw [lead_succ]; simp [x]; omega
  · rw [lead_succ _ (b+1)]; simp [y]; omega

end Ruliology.CellularAutomata.BallotReturns

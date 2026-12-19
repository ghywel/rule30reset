module
public import Small
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry

/-!
# Deeper compulsory simultaneous flips at period three

The kit's eastern prohibitions imply long monochromatic gate runs.
Combining these with the first-difference diagonal identifies a single
lag at will for 011, with sharper bounds for one- and two-cycle lags.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SmallReversals
open Rule30Jen Rule30Entry Rule30EtherThree Rule30PeriodThreeEntry

private abbrev FreeStream (f : Nat → Bool) :=
  ∀ k > 0, ∀ M : Nat, ∃ j ≥ M, f j ≠ f (j+k)

private theorem has01 {f : Nat → Bool} (live : FreeStream f) :
    ∃ i, f i = false ∧ f (i+1) = true := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,_,e⟩ := live 1 (by decide) 0
  have a : f (i+1) = false := by
    cases u : f (i+1)
    · rfl
    cases z : f i
    · exact (bad ⟨i,z,u⟩).elim
    · exact (e (z.trans u.symm)).elim
  have later (n : Nat) : f (i+1+n) = false := by
    induction n with
    | zero => exact a
    | succ n ih =>
      cases z : f (i+1+n+1)
      · rfl
      · exact (bad ⟨_,ih,z⟩).elim
  obtain ⟨j,hj,z⟩ := live 1 (by decide) (i+1)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact z ((later n).trans (later (n+1)).symm)

private theorem noLoop {f : Nat → Bool} (live : FreeStream f) (p : Nat) (hp : 0 < p)
    (start : Nat) (anchor : Nat → Prop) (h : anchor start)
    (step : ∀ i, anchor i → anchor (i+p) ∧ ∀ r < p, f (i+r) = f (i+p+r)) : False := by
  have walk (j : Nat) : anchor (start+p*j) := by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc]; exact (step _ ih).1
  obtain ⟨i,hi,e⟩ := live p hp start
  let k := (i-start)/p
  let r := (i-start)%p
  have eq : start+p*k+r = i := by
    have := Nat.mod_add_div (i-start) p
    unfold k r
    omega
  apply e
  have q := (step _ (walk k)).2 r (Nat.mod_lt _ hp)
  rwa [eq,show start+p*k+p+r=i+p by omega] at q

private abbrev Avoid (f : Nat → Bool) (words : List (List Bool)) :=
  ∀ i : Nat, ∀ w ∈ words, ¬ ∀ j, j < w.length → f (i+j) = w.getD j false

private theorem gate001 {f : Nat → Bool} (live : FreeStream f) (a : Avoid f words001) :
    ∃ n, ∀ j < 4, f (n+j) = f n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,hu⟩ := has01 live
  have pattern (i : Nat) (c : f i = false ∧ f (i+1) = true) :
      f (i+2) = true ∧ f (i+3) = false ∧ f (i+4) = false ∧
      f (i+5) = false ∧ f (i+6) = true := by
    have z : f (i+2) = true := by
      cases h : f (i+2) with
      | true => rfl
      | false =>
        apply False.elim
        apply a i [false,true,false] (by decide)
        intro j hj
        change j < 3 at hj
        rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
        · exact c.1
        · exact c.2
        · exact h
    have endBlack (k : Nat) (p : f k = true) (q : f (k+1) = false) :
        f (k+2) = false ∧ f (k+3) = false ∧ f (k+4) = true := by
      have x : f (k+2) = false := by
        cases h : f (k+2)
        · rfl
        apply False.elim
        apply a k [true,false,true] (by decide)
        intro j hj
        change j < 3 at hj
        rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
        · exact p
        · exact q
        · exact h
      have y : f (k+3) = false := by
        cases h : f (k+3)
        · rfl
        apply False.elim
        apply a k [true,false,false,true] (by decide)
        intro j hj
        change j < 4 at hj
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
        · exact p
        · exact q
        · exact x
        · exact h
      refine ⟨x,y,?_⟩
      cases h : f (k+4) with
      | true => rfl
      | false =>
        apply False.elim
        apply no
        refine ⟨k+1,fun j hj => ?_⟩
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
        · rfl
        · exact x.trans q.symm
        · exact y.trans q.symm
        · exact h.trans q.symm
    have q : f (i+3) = false := by
      cases h : f (i+3)
      · rfl
      have r : f (i+4) = false := by
        cases e : f (i+4)
        · rfl
        apply False.elim
        apply no
        refine ⟨i+1,fun j hj => ?_⟩
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
        · rfl
        · exact z.trans c.2.symm
        · exact h.trans c.2.symm
        · exact e.trans c.2.symm
      obtain ⟨l,m,n⟩ := endBlack (i+3) h r
      apply False.elim
      apply a i [false,true,true,true,false,false,false,true] (by decide)
      intro j hj
      change j < 8 at hj
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c.1
      · exact c.2
      · exact z
      · exact h
      · exact r
      · exact l
      · exact m
      · exact n
    exact ⟨z,q,endBlack (i+2) z q⟩
  apply noLoop live 5 (by decide) u (fun i => f i=false ∧ f (i+1)=true) hu
  intro i h
  obtain ⟨l,m,n,o,z⟩ := pattern i h
  have next : f (i+5)=false ∧ f (i+5+1)=true := ⟨o,z⟩
  obtain ⟨l',m',n',_,_⟩ := pattern (i+5) next
  refine ⟨next,fun r hr => ?_⟩
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact h.1.trans next.1.symm
  · exact h.2.trans next.2.symm
  · exact l.trans l'.symm
  · exact m.trans m'.symm
  · exact n.trans n'.symm

private theorem afterWhite {f : Nat → Bool} (a : Avoid f words011) (i : Nat) (p : f i=false) :
    f (i+1) = true ∧ f (i+2) = true := by
  have first : f (i+1) = true := by
    cases b : f (i+1) with
    | true => rfl
    | false =>
      apply False.elim
      apply a i [false,false] (by decide)
      intro j hj
      change j < 2 at hj
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · exact p
      · exact b
  refine ⟨first,?_⟩
  cases v : f (i+2) with
  | true => rfl
  | false =>
    apply False.elim
    apply a i [false,true,false] (by decide)
    intro j hj
    change j < 3 at hj
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact p
    · exact first
    · exact v

private theorem gate011 {f : Nat → Bool} (live : FreeStream f) (a : Avoid f words011) :
    ∃ n, ∀ j < 5, f (n+j) = true := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,h,_⟩ := has01 live
  apply noLoop live 3 (by decide) u (fun i => f i=false) h
  intro i p
  obtain ⟨q,z⟩ := afterWhite a i p
  have next : f (i+3) = false := by
    cases s : f (i+3)
    · rfl
    have t : f (i+4) = true := by
      cases b : f (i+4) with
      | true => rfl
      | false =>
        apply False.elim
        apply a i [false,true,true,true,false] (by decide)
        intro j hj
        change j < 5 at hj
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
        · exact p
        · exact q
        · exact z
        · exact s
        · exact b
    have v : f (i+5) = true := by
      cases b : f (i+5) with
      | true => rfl
      | false =>
        apply False.elim
        apply a i [false,true,true,true,true,false] (by decide)
        intro j hj
        change j < 6 at hj
        rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
        · exact p
        · exact q
        · exact z
        · exact s
        · exact t
        · exact b
    apply False.elim
    apply no
    refine ⟨i+1,fun j hj => ?_⟩
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact q
    · exact z
    · exact s
    · exact t
    · exact v
  obtain ⟨q',z'⟩ := afterWhite a (i+3) next
  refine ⟨next,fun r hr => ?_⟩
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact p.trans next.symm
  · exact q.trans q'.symm
  · exact z.trans z'.symm

private theorem pair011 {f : Nat → Bool} (a : Avoid f words011) (k : Nat) :
    ∃ i, i+2 ≤ 5 ∧ ∀ j < 2, f (k+i+j) = true := by
  suffices ∃ i, i+2 ≤ 5 ∧ f (k+i)=true ∧ f (k+i+1)=true by
    obtain ⟨i,hi,b,c⟩ := this
    refine ⟨i,hi,fun j hj => ?_⟩
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact b
    · exact c
  cases x : f k
  · exact ⟨1,by decide,afterWhite a _ x⟩
  cases y : f (k+1)
  · exact ⟨2,by decide,afterWhite a _ y⟩
  exact ⟨0,by decide,x,y⟩

private abbrev Gate (A i : Nat) := cell (A+3*i) 1

private theorem liveGate {T H r A : Nat} (clock : Clock T 3) (free : OneFree T H 3 r)
    (hT : T ≤ H) (hA : H ≤ A) (phase : (A-T)%3 = r) : FreeStream (Gate A) := by
  intro k hk M
  obtain ⟨t,lo,_,q,_,op,_⟩ :=
    prescribed (S:=A+3*M) (h:=3*k) (by decide) clock free hT (by omega)
      (by omega) (Nat.dvd_mul_right _ _)
  let i := (t-A)/3
  have it : t = A+3*i := by unfold i; omega
  have first := congrFun op (⟨0,by decide⟩ : Fin (2*3+1))
  change cell (t+3*k) 1 = !cell t 1 at first
  refine ⟨i,by omega,?_⟩
  unfold Gate
  rw [Nat.mul_add,← Nat.add_assoc, ← it,first]
  cases cell t 1 <;> decide

/-- Every positive lag multiplier has arbitrarily late flips on a given
number of sites at one prescribed phase. -/
def AtDepth (T r lag D : Nat) : Prop :=
  ∀ S, ∃ t, S+(D-1) ≤ t ∧ (t-T)%3 = r ∧ cell t 0 = false ∧
    aligned D (t+lag) = (fun j => !aligned D t j)

/-- L matching free bits give 3L+2 matching dates, hence a reversal of
depth 3L+3 at the next discrepancy. -/
private theorem deep {T H r A S : Nat} (clock : Clock T 3)
    (free : OneFree T H 3 r) (hT : T ≤ H) (hA : H+2 ≤ A) (hs : S+2 ≤ A)
    (phase : (A-T)%3 = r) (k n L : Nat) (pos : 0 < k)
    (matchG : ∀ j < L, Gate A (n+j) = Gate A (n+j+k)) :
    ∃ t, S+(3*L+3-1) ≤ t ∧ (t-T)%3 = r ∧ cell t 0 = false ∧
      aligned (3*L+3) (t+3*k) = (fun j => !aligned (3*L+3) t j) := by
  let a := A+3*n-2
  have centerEq (t : Nat) (late : H ≤ t) : cell t 0 = cell (t+3*k) 0 :=
    clock _ _ (by omega) (by omega) (by omega)
  have ha : H ≤ a := by unfold a; omega
  have initial (i : Nat) (hi : i < 3*L+3-1) : cell (a+i) (-1) = cell (a+3*k+i) (-1) := by
    rw [show a+3*k+i = a+i+3*k by omega]
    by_cases q : (a+i-T)%3 = r
    · let j := i/3
      have eq : a+i=A+3*(n+j) := by unfold j a at *; omega
      have g := matchG j (by unfold j; unfold a at *; omega)
      unfold Gate at g
      rw [Nat.mul_add 3 (n+j),← Nat.add_assoc,← eq] at g
      change cell (a+i) (0-1) = cell (a+i+3*k) (0-1)
      rw [cell_left _ 0,cell_left _ 0,show (0:Int)+1=1 by decide,g,centerEq (a+i) (by omega),
        show a+i+3*k+1 = a+i+1+3*k by omega,centerEq (a+i+1) (by omega)]
    exact free _ _ (by omega) (by omega) (by omega) q
  obtain ⟨i,_,d,w,f,_⟩ := alignedWitness a (a+3*k) (3*L+3) (by omega) (fun j _ => by
    rw [show a+3*k+j = a+j+3*k by omega]
    exact centerEq _ (by omega)) initial
  rw [show a+3*k+i = a+i+3*k by omega] at f
  refine ⟨a+i,by unfold a at *; omega,?_,w,f⟩
  apply Classical.byContradiction
  intro other
  have q := free (a+i) (a+i+3*k) (by omega) (by omega) (by omega) other
  have opposite := congrFun f (⟨1,by omega⟩ : Fin (3*L+3+1))
  change cell (a+i+3*k) (-1) = !cell (a+i) (-1) at opposite
  rw [← q] at opposite
  exact (by decide : ∀ b : Bool, b ≠ !b) _ opposite

/-- The four eastern prohibitions and the 001 skeleton imply depth twelve
for a one-block lag and depth nine for a two-block lag. -/
theorem deep001 {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w001 (t-T)) :
    AtDepth T 1 3 12 ∧ AtDepth T 1 6 9 := by
  have cl : Clock T 3 := by
    intro t u a b e
    rw [h t a,h u b]
    unfold wordAt3
    rw [e]
  obtain ⟨H,late,g⟩ := col_m1_001_skeleton T h
  have free : OneFree T H 3 1 := by
    intro t u a b e f
    rcases (show (t-T)%3 = 0 ∨ (t-T)%3 = 2 by omega) with z|z
    · exact ((g t a).1 z).trans ((g u b).1 (e.symm.trans z)).symm
    · exact ((g t a).2.2 z).trans ((g u b).2.2 (e.symm.trans z)).symm
  have main (k L : Nat) (pos : 0 < k) (eq : k+L = 4) :
      AtDepth T 1 (3*k) (3*L+3) := by
    intro S
    let A := T+3*(S+H+T+200)+1
    have a : H+2 ≤ A := by unfold A; omega
    have b : S+2 ≤ A := by unfold A; omega
    have phase : (A-T)%3=1 := by unfold A; omega
    have z : Avoid (Gate A) words001 := by
      intro i w hw read
      apply centre_free_001 h (t:=A+3*i) (by unfold A; omega) (by rw [show A+3*i-T=A-T+3*i by omega,Nat.add_mul_mod_self_left,phase]) hw
      intro j hj
      rw [Nat.add_assoc,←Nat.mul_add]
      exact read j hj
    obtain ⟨n,q⟩ := gate001 (liveGate cl free late (by omega) phase) z
    apply deep cl free late a b phase k n L pos
    intro j hj
    rw [Nat.add_assoc]
    exact (q _ (by omega)).trans (q _ (by omega)).symm
  exact ⟨main 1 3 (by decide) rfl,main 2 2 (by decide) rfl⟩

/-- The 011 eastern gate has arbitrarily late five-black strings. Across any
shift these contain an agreeing pair. Across one or two blocks they force at
least four or three agreements, respectively. -/
theorem deep011 {T : Nat}
    (h : ∀ t, T ≤ t → cell t 0 = wordAt3 w011 (t-T)) :
    AtDepth T 0 3 15 ∧ AtDepth T 0 6 12 ∧
    ∀ k > 0, AtDepth T 0 (3*k) 9 := by
  have cl : Clock T 3 := by
    intro t u a b e
    rw [h t a,h u b]
    unfold wordAt3
    rw [e]
  have free : OneFree T T 3 0 := by
    intro t u a b e f
    have y : cell t 0 = true := by
      rw [h t a]
      unfold wordAt3
      rcases (show (t-T)%3=1 ∨ (t-T)%3=2 by omega) with g|g <;> rw [g] <;> rfl
    change cell t (0-1) = cell u (0-1)
    rw [cell_left _ 0,cell_left _ 0,← cl _ _ a b e,y,Bool.true_or,Bool.true_or,
      cl (t+1) (u+1) (by omega) (by omega) (by omega)]
  have main (k L : Nat) (pos : 0 < k) (eq : k+L=5 ∨ L=2) :
      AtDepth T 0 (3*k) (3*L+3) := by
    intro S
    let A := T+3*(S+T+830)
    have a : T+2 ≤ A := by unfold A; omega
    have b : S+2 ≤ A := by unfold A; omega
    have phase : (A-T)%3=0 := by unfold A; omega
    have z : Avoid (Gate A) words011 := by
      intro i w hw read
      apply centre_free_011 h (t:=A+3*i) (by unfold A; omega) (by omega) hw
      intro j hj
      rw [Nat.add_assoc,←Nat.mul_add]
      exact read j hj
    obtain ⟨n,q⟩ := gate011 (liveGate cl free (Nat.le_refl T) (by omega) phase) z
    rcases eq with e|rfl
    · apply deep cl free (Nat.le_refl T) a b phase k n L pos
      intro j hj
      rw [Nat.add_assoc]
      exact (q _ (by omega)).trans (q _ (by omega)).symm
    obtain ⟨i,hi,hi'⟩ := pair011 z (n+k)
    apply deep cl free (Nat.le_refl T) a b phase k (n+i) 2 pos
    intro j hj
    rw [show n+i+j=n+(i+j) by omega,show n+(i+j)+k=n+k+i+j by omega]
    exact (q _ (by omega)).trans (hi' j hj).symm
  exact ⟨main 1 4 (by decide) (Or.inl rfl),main 2 3 (by decide) (Or.inl rfl),
    fun k hk => main k 2 hk (Or.inr rfl)⟩

end Ruliology.CellularAutomata.Rule30SmallReversals

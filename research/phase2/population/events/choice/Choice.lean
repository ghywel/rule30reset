module
public import Pulse

/-!
# The first three-column break and the first deadline for the centre
Times start at launch. D = d+1 is counted at the second white.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Choice
open West Pulse Rule30Jen Rule30Realization

def AtCentre (x : History) (s d : Nat) :=
  Band x s (-1) d ∧ x (s+d) 0 = false ∧ x (s+d+1) 0 = false

def Locked (x : History) (s d : Nat) :=
  ∃ m, d=m+2 ∧ triple x (s+m) (-1) = (false,false,true) ∧
    triple x (s+m+1) (-1) = (true,true,true) ∧
    triple x (s+m+2) (-1) = (false,false,false)

variable {x : History} {s d : Nat}

theorem quiet (h : AtCentre x s d) : Quiet x s d := by
  intro k hk a
  have z := h.1 k hk
  simp [triple,active,a.1,a.2] at z

private def splice (x : History) (s : Nat) (y : Row) (i : Int) :=
  if 0<i then y (i-1).toNat else x s i

def Repairs (x : History) (s d : Nat) (y : Row) (o : Nat) :=
  ∀ i, i≤d → (i<d → x (s+i) 0 = drive (o+i)) ∧
    (x (s+i) 0 = false → run y (o+i) 0 = !x (s+i) (-1))

private theorem postpone (law : Law x) (q : Quiet x s d) {y : Row} {o : Nat}
    (h : Repairs x s d y o) : ¬Forces (left x s) (x s 0) (d+1) := by
  let z := evol (splice x s (run y o))
  have lz : Law z := law_evol _
  have L : left z 0 = left x s := by
    funext i
    change splice x s (run y o) (-1-i) = _
    rw [splice,ite_eq_right (by omega)];rfl
  have c : z 0 0 = x s 0 := rfl
  have aux : ∀ n, n≤d → Quiet z 0 n ∧ ∀ i : Nat, z n (1+i) = run y (o+n) i := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by intro;omega,?_⟩
      intro i
      change splice x s (run y o) (1+i) = _
      rw [splice,ite_eq_left (by omega),show (1+(i:Int)-1).toNat=i by omega];rfl
    | succ n ih =>
      intro a
      obtain ⟨qn,r⟩ := ih (by omega)
      have qx : Quiet x s n := fun k hk => q k (by omega)
      obtain ⟨cn,ln⟩ := west_decides lz law qn qx L c n (by omega)
      have wn : z n (-1) = x (s+n) (-1) := by simpa [left] using congrFun ln 0
      rw [Nat.zero_add] at cn
      refine ⟨?_,?_⟩
      · intro i l
        by_cases b : i<n
        · exact qn i b
        rw [show i=n by omega,Nat.zero_add,centre_step lz,cn,wn,show z n 1 = _ from r 0]
        rintro ⟨e,f⟩
        rw [e,(h n (by omega)).2 e] at f
        cases j : x (s+n) (-1) <;> simp [j,rule] at f
      intro i
      rw [lz, Nat.add_succ, Pulse.run]
      cases i with
      | zero =>
        change rule (z n 0) (z n (1+↑(0:Nat))) (z n (1+↑(1:Nat))) = _
        rw [cn,(h n (by omega)).1 a,r,r];rfl
      | succ i =>
        rw [show 1+((i+1:Nat):Int)-1=1+(i:Int) by omega,
            show 1+((i+1:Nat):Int)+1=1+((i+2:Nat):Int) by omega,r,r,r];rfl
  intro H
  obtain ⟨qn,r⟩ := aux d (by omega)
  apply H z lz L c
  intro i hi
  by_cases a : i<d
  · exact qn i a
  obtain ⟨cn,ln⟩ := west_decides lz law qn q L c d (by omega)
  have wn : z d (-1) = x (s+d) (-1) := by simpa [left] using congrFun ln 0
  rw [Nat.zero_add] at cn
  rw [show i=d by omega,Nat.zero_add,centre_step lz,cn,wn,show z d 1 = _ from r 0]
  rintro ⟨e,f⟩
  rw [e,(h d (by omega)).2 e] at f
  cases j : x (s+d) (-1) <;> simp [j,rule] at f

theorem locked (law : Law x) (h : AtCentre x s d) (a : Locked x s d) :
    Forces (left x s) (x s 0) (d+1) := by
  intro z lz L c q
  have e := west_decides law lz (quiet h) (show Quiet z 0 d from fun k l => q k (by omega)) L.symm c.symm
  obtain ⟨m,rfl,g,j,k⟩ := a
  have v (t : Nat) (l : t ≤ m+2) : symOf z t = symOf x (s+t) := by
    obtain ⟨b,p⟩ := e t l
    have w := congrFun p 0
    simp only [left,Int.natCast_zero,Int.sub_zero,Nat.zero_add] at w
    rw [Nat.zero_add] at b
    rw [symOf,symOf,b,w]
  apply golden z lz m
  · simp [Reads,v m (by omega),v (m+1) (by omega),v (m+2) (by omega)]
    simp [triple, Nat.add_assoc] at g j k
    simp [symOf,g,j,k]
  · simpa using Quiet.drop (s:=0) (m:=m) (n:=3) q

private def Final (A B C : Triple) : Prop :=
  (A=(false,false,true) ∧ B=(true,true,true) ∧ C=(false,false,false)) ∨
  (A=(false,true,false) ∧ B=(true,true,true) ∧ C=(false,false,false)) ∨
  (A=(true,false,false) ∧ B=(true,true,true) ∧ C=(false,false,false)) ∨
  (A=(false,true,true) ∧ B=(true,true,false) ∧ C=(true,false,true))

set_option synthInstance.maxSize 2048 in
private theorem endpoint {m : Nat} (law : Law x) (h : AtCentre x s (m+2)) :
    Final (triple x (s+m) (-1)) (triple x (s+m+1) (-1)) (triple x (s+m+2) (-1)) := by
  have tab : ∀ a b c d e f g : Bool,
      let A := (c,d,e)
      let u := rule a b c
      let v := rule b c d
      let w := rule c d e
      let z := rule d e f
      let y := rule e f g
      let B := (v,w,z)
      let C := (rule u v w,rule v w z,rule w z y)
      active A B = true → active B C = true → C.2.1 = false →
      rule C.1 C.2.1 C.2.2 = false → Final A B C := by unfold Final;dsimp only;decide +kernel
  have r := tab (x (s+m) (-3)) (x (s+m) (-2)) (x (s+m) (-1))
    (x (s+m) 0) (x (s+m) 1) (x (s+m) 2) (x (s+m) 3)
  have a := h.1 m (by omega)
  have b := h.1 (m+1) (by omega)
  have c := h.2.1
  have e := h.2.2
  rw [centre_step law] at e
  unfold Law at law
  simp only [←Nat.add_assoc, triple, law,Int.reduceSub,Int.reduceAdd] at a b c e ⊢
  exact r a b c e

private theorem along (law : Law x) {m : Nat} (h : Band x s (-1) (m+2))
    (i : Nat) (l : i ≤ m) (nz : i≠0 ∨ triple x s (-1) ≠ (false,true,false)) :
    triple x (s+i) (-1) = motif (phase (triple x s (-1))+2*i) := by
  by_cases z : i=0
  · subst i
    have g := nz.resolve_left (by simp)
    by_cases a : 0<m
    · exact (first law (show Band x s (-1) 3 from fun k u => h k (by omega))).1.resolve_right g
    have t := h 0 (by omega)
    have q : ∀ a b c d e : Bool, (a,b,c) ≠ (false,true,false) →
        active (a,b,c) (d,rule a b c,e) = true → (a,b,c)=motif (phase (a,b,c)) := by
      decide +kernel
    simp [triple] at t
    exact q _ _ _ (x (s+1) (-1)) (x (s+1) 1) g (by simpa [centre_step law] using t)
  exact cycle law h i (by omega) (by omega)

private theorem phase_of (law : Law x) {m : Nat} (h : Band x s (-1) (m+2))
    (a : triple x (s+m) (-1) ≠ (false,true,false)) :
    (phase (triple x s (-1))+2*m)%5 = phase (triple x (s+m) (-1)) := by
  have e : ∀ p, phase (motif p) = p%5 := by
    intro p
    have j : motif p = motif (p%5) := by
      simp only [motif,bit, Prod.mk.injEq,decide_eq_decide];omega
    rw [j]
    have f : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rcases f with f|f|f|f|f <;> rw [f] <;> rfl
  have v : m≠0 ∨ triple x s (-1) ≠ (false,true,false) := by
    by_cases m0 : m=0
    · subst m;exact Or.inr a
    exact Or.inl m0
  have y := congrArg phase (along law h m (by omega) v)
  rw [e] at y;exact y.symm

private theorem align {m a : Nat} (l : a=2 ∨ a=3)
    (p : (phase (triple x s (-1)) + 2*m)%5 = (3+2*a)%5) :
    ∃ k o, o+m=5*k+a ∧ (o=0 ↔ triple x s (-1)=(false,true,false)) ∧
      phase (triple x s (-1))%5 = (3+2*o)%5 := by
  by_cases g : triple x s (-1)=(false,true,false)
  · rw [g] at p ⊢
    change (3+2*m)%5 = _ at p
    refine ⟨m/5,0,?_,by simp,rfl⟩
    rcases l with l|l <;> subst a <;> omega
  refine ⟨m+1,5*(m+1)+a-m,by omega,by simp [g];omega,?_⟩
  rcases l with l|l <;> subst a <;> omega

private theorem early {m k o : Nat} (law : Law x) (h : Band x s (-1) (m+2))
    (off : o=0 ↔ triple x s (-1)=(false,true,false))
    (ph : phase (triple x s (-1))%5 = (3+2*o)%5) (i : Nat)
    (l : i ≤ m) (u : o+i ≤ 5*k+3) :
    (x (s+i) 0 = drive (o+i)) ∧
    (x (s+i) 0 = false → Pulse.run (seed k) (o+i) 0 = !x (s+i) (-1)) := by
  by_cases z : o+i=0
  · have e := off.mp (by omega)
    rw [show i=0 by omega,show o=0 by omega]
    simp [triple] at e
    simp [e,drive]
  have nz : i≠0 ∨ triple x s (-1) ≠ (false,true,false) := by
    by_cases a : i=0
    · exact Or.inr (fun b => z (by have := off.mpr b;omega))
    exact Or.inl a
  have e := along law h i l nz
  simp [triple,motif] at e
  simp [triple] at ph
  have w : (phase (x s (-1), x s 0, x s 1)+2*i)%5=(2*(o+i)+3)%5 := by
    rw [Nat.add_mod,ph,←Nat.add_mod,show 3+2*o+2*i=2*(o+i)+3 by omega]
  have j : x (s+i) 0 = drive (o+i) := by
    rw [e.2.1,drive,decide_eq_false z,Bool.false_or]
    unfold bit
    rw [Nat.add_mod (phase _ + 2*i), w, ←Nat.add_mod, Nat.add_assoc]
  refine ⟨j,?_⟩
  intro c
  have dr := j.symm.trans c
  have dn : ¬ (2*(o+i)+4)%5<3 := by
    simp [drive,bit] at dr
    omega
  have r : Pulse.run (seed k) (o+i) 0 = bit (2*(o+i)) := by
    obtain ⟨past,here,two,_,_,_⟩ := pulse k
    by_cases b : o+i < 5*k
    · exact past _ b dr
    have q : o+i=5*k ∨ o+i=5*k+1 ∨ o+i=5*k+2 ∨ o+i=5*k+3 := by omega
    rcases q with q|q|q|q
    · rw [q,here (by omega),bit,eq_comm,decide_eq_true_eq];omega
    · rw [q] at dn;omega
    · rw [q,two,bit,eq_comm,decide_eq_false_iff_not];omega
    · rw [q] at dn;omega
  rw [r,e.1]
  unfold bit
  rw [w]
  generalize 2*(o+i) = v at dn ⊢
  have z0 : v%5=0 ∨ v%5=1 ∨ v%5=2 ∨ v%5=3 ∨ v%5=4 := by omega
  rw [Nat.add_mod] at dn ⊢
  rcases z0 with a|a|a|a|a <;> rw [a] at dn ⊢ <;> first | rfl | contradiction

private theorem long_repair {m : Nat} (law : Law x) (h : AtCentre x s (m+2))
    (last : (triple x (s+m) (-1) = (true,false,false) ∧
      triple x (s+m+1) (-1) = (true,true,true) ∧ triple x (s+m+2) (-1) = (false,false,false)) ∨
      (triple x (s+m) (-1) = (false,true,true) ∧
      triple x (s+m+1) (-1) = (true,true,false) ∧ triple x (s+m+2) (-1) = (true,false,true))) :
    ¬Forces (left x s) (x s 0) (m+2+1) := by
  have a : triple x (s+m) (-1) ≠ (false,true,false) := by
    rcases last with l|l <;> rw [l.1] <;> decide
  have p := phase_of law h.1 a
  have z : ∃ j, (j=2 ∨ j=3) ∧ (phase (triple x s (-1))+2*m)%5=(3+2*j)%5 ∧
      x (s+m+1) 0 = true ∧ x (s+m+2) (-1) = decide (j=3) := by
    rw [p]
    rcases last with l|l
    · rw [l.1];simp [triple] at l;exact ⟨2,Or.inl rfl,rfl,l.2.1.2.1,l.2.2.1⟩
    · rw [l.1];simp [triple] at l;exact ⟨3,Or.inr rfl,rfl,l.2.1.2.1,l.2.2.1⟩
  obtain ⟨j,b,y,c,w⟩ := z
  obtain ⟨k,o,t,g,v⟩ := align b y
  apply postpone law (quiet h) (y:=seed k) (o:=o)
  intro i l
  by_cases d : i≤m
  · have e := early (k:=k) law h.1 g v i d (by omega)
    exact ⟨fun _ => e.1,e.2⟩
  rcases (show i=m+1 ∨ i=m+2 by omega) with r|r <;> subst i
  · rw [←Nat.add_assoc s,←Nat.add_assoc o,t,c]
    simp [drive,bit]
    rcases b with b|b <;> subst j <;> omega
  rw [←Nat.add_assoc s,←Nat.add_assoc o,t,w]
  obtain ⟨_,_,_,_,e,f⟩ := pulse k
  refine ⟨by intro;omega,fun _ => ?_⟩
  rcases b with b|b <;> subst j
  · exact e
  exact f

/-- The deadline is sharp at a first WCE break including C if and only if
the last three triples before the break are 001,111,000. -/
theorem choice (law : Law x) (h : AtCentre x s d) :
    Forces (left x s) (x s 0) (d+1) ↔ Locked x s d := by
  refine ⟨?_, locked law h⟩
  intro f
  match d with
  | 0 =>
    exfalso
    apply postpone law (quiet h) (o:=0) (y:=fun _ => !x s (-1)) _ f
    intro i hi
    rw [show i=0 by omega]
    exact ⟨by intro;omega,fun _ => rfl⟩
  | 1 =>
    exfalso
    have c : x s 0 = true := by
      have t := h.1 0 (by decide)
      simp [active,triple,h.2.1] at t;exact t.1.2
    apply postpone law (quiet h) (o:=0) (y:=fun _ => x (s+1) (-1)) _ f
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with j|j <;> subst i
    · exact ⟨fun _ => c,by simp [c]⟩
    refine ⟨by intro;omega,fun _ => ?_⟩
    change rule true (x (s+1) (-1)) (x (s+1) (-1)) = _
    cases x (s+1) (-1) <;> rfl
  | m+2 =>
    rcases endpoint law h with a|a|a
    · exact ⟨m,rfl,a⟩
    · exfalso
      have m0 : m=0 := by
        by_cases e : m=0
        · exact e
        have v := along law h.1 m (by omega) (Or.inl e)
        rw [a.1] at v
        have imposs : ∀ p, (false,true,false) ≠ motif p := by
          intro p
          have z : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
          rcases z with z|z|z|z|z <;> simp [motif,bit,Nat.add_mod p,z]
        exact False.elim (imposs _ v)
      subst m
      simp [triple] at a
      apply postpone law (quiet h) (o:=0) (y:=fun _ => true) _ f
      intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with j|j|j <;> subst i
      · exact ⟨fun _ => a.1.2.1,by simp [a]⟩
      · exact ⟨fun _ => a.2.1.2.1,by simp [a]⟩
      refine ⟨by intro;omega,fun _ => ?_⟩
      rw [show s+2=s+1+1 by rfl,a.2.2.1];rfl
    · exact False.elim (long_repair law h a f)

/-- The true history excludes every earlier deadline for the same launch. -/
theorem first_deadline (law : Law x) (h : AtCentre x s d) :
    ((∀ n, n≤d → ¬Forces (left x s) (x s 0) n) ∧
      Forces (left x s) (x s 0) (d+1)) ↔ Locked x s d := by
  refine ⟨fun g => (choice law h).mp g.2,fun a => ⟨?_,locked law h a⟩⟩
  intro n hn H
  apply H (fun t => x (s+t)) (fun t i => law (s+t) i) rfl rfl
  intro i hi
  simpa [Nat.add_assoc] using quiet h i (by omega)

end Ruliology.CellularAutomata.Rule30EventWords.Choice

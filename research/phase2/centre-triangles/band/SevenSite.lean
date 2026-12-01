import Ruliology.CellularAutomata.Rule30FiniteStrips
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-! An ordinary all-white base of width three forces its middle cell white
one tick later. Every seven-column band must contain such a base in a
controlled time interval on any row with a leftmost black cell. -/
namespace Rule30TriangleBand

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates

private abbrev Word := Fin (2^7)
private def next (r : Word) (a b : Bool) : Word :=
  ⟨stripStep 7 a b r, stripStep_lt ..⟩
private def base (r : Word) (j : Fin 5) : Prop :=
  r.val.testBit j = false ∧ r.val.testBit (j.val+1) = false ∧ r.val.testBit (j.val+2) = false
private instance (r : Word) (j : Fin 5) : Decidable (base r j) := by unfold base; infer_instance
private def clean (r : Word) := ∀ j, ¬base r j
private instance (r : Word) : Decidable (clean r) := by unfold clean; infer_instance
/-- Four successive forward viability tests; bit r is an accepted row. -/
private def table : Nat → Nat
  | 0 => 0xfefcfef0fefcfe00fefcfef0fefc0000
  | 1 => 0x7c3ef00e7c7e000e7c3ef03e7c0000
  | 2 => 0x783cc00e7070000e783cc03c700000
  | 3 => 0x3814c002307000023814c014700000
  | _ => 0x381480022060000238148014600000

private def core (r : Word) : Bool :=
  [21,22,28,39,42,51,52,53,57,78,85,103,106,115,116,117].contains r.val
private def late (r : Word) : Bool :=
  [22,28,39,51,52,57,78,103,115,116].contains r.val
private def wave (r : Word) : Bool := [22,28,39,51,57,78,103,115].contains r.val
private def phase (r : Word) : Nat :=
  match r.val with | 28 => 0 | 39 | 103 => 1 | 57 => 2 | 22 | 78 => 3 | _ => 4
private def pair (r : Word) := (r.val.testBit 0, r.val.testBit 1)
private def readPair : Nat → Bool × Bool
  | 0 => (false,false) | 1 | 4 => (true,true) | 2 => (true,false) | _ => (false,true)

private theorem table_base : ∀ r : Word, clean r → (table 0).testBit r = true := by decide +kernel
private theorem table_step : ∀ (k : Fin 4) (r : Word) (a b : Bool),
    clean r → (table k).testBit (next r a b) = true → (table (k.val+1)).testBit r = true := by decide +kernel
private theorem core_enter : ∀ (r : Word) (a b : Bool), clean r →
    (table 4).testBit (next r a b) = true → core (next r a b) = true := by decide +kernel
private theorem laws : ∀ (r : Word) (a b : Bool), core r → core (next r a b) →
    (late r → wave (next r a b)) ∧
    (wave r → late r ∧ phase (next r a b) = (phase r+1)%5) ∧
    (late r = false → late (next r a b) = false → pair r = pair (next r a b)) := by decide +kernel
private theorem phase_pair : ∀ r : Word, wave r → pair r = readPair (phase r) := by decide +kernel

private def row (x : Int → Bool) (t : Nat) (i : Int) : Word :=
  ⟨Rule30FiniteStrips.encRow x t (i-1) 7, (Rule30FiniteStrips.enc_encRow 7 t (i-1)).1⟩
private theorem row_bit (x : Int → Bool) (t : Nat) (i : Int) (j : Nat) (h : j<7) :
    (row x t i).val.testBit j = evol x t (i+j) := by
  simpa [row] using (Rule30FiniteStrips.enc_encRow (x:=x) 7 t (i-1)).2 j h
private theorem row_step (x : Int → Bool) (t : Nat) (i : Int) :
    row x (t+1) i = next (row x t i) (evol x t (i-1)) (evol x t (i+7)) := by
  have hs := Rule30FiniteStrips.enc_step (Rule30FiniteStrips.enc_encRow (x:=x) 7 t (i-1))
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k<7
  · rw [row_bit x (t+1) i k hk]
    simpa [next,row] using (hs.2 k hk).symm
  · have hle : 2^7≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (row x (t+1) i).isLt hle),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (next ..).isLt hle)]

private theorem trimmed (x : Int → Bool) (i : Int) (T E : Nat)
    (avoid : ∀ t,T≤t → t≤E → clean (row x t i)) :
    ∀ t, T<t → t+4≤E → core (row x t i) := by
  have future (k : Nat) (hk : k≤4) : ∀ t,T≤t → t+k≤E →
      (table k).testBit (row x t i) = true := by
    induction k with
    | zero => intro t lt ht; exact table_base _ (avoid t lt (by omega))
    | succ k ih =>
      intro t lo hi
      have h := ih (by omega) (t+1) (by omega) (by omega)
      rw [row_step] at h
      exact table_step ⟨k,by omega⟩ _ _ _ (avoid t lo (by omega)) h
  intro t lo hi
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have f := future 4 (by decide) (u+1) (by omega) hi
  rw [row_step] at f ⊢
  exact core_enter _ _ _ (avoid u (by omega) (by omega)) f

private theorem no_lag (x : Int → Bool) (lo i : Int) (edge : x lo = true)
    (left : ∀ z<lo,x z = false) (s p : Nat) (hp : 0<p) (m : Nat)
    (whereEdge : i-(m:Int)=lo-(s+p:Nat))
    (lag : ∀ a, a≤m → pair (row x (s+a) i) = pair (row x (s+p+a) i)) : False := by
  apply Rule30FiniteMaskedJen.window_jen_col edge left (i:=i) m (by omega : s<s+p) whereEdge
  · intro a ha
    simpa only [pair,row_bit x _ i 0 (by decide),Int.ofNat_zero,Int.add_zero] using
      congrArg Prod.fst (lag a ha)
  · intro a ha
    have h := congrArg (fun w : Bool × Bool => w.1 || w.2) (lag a (by omega))
    simpa [pair,Rule30FiniteMaskedJen.orCol,row_bit x _ i 0 (by decide),row_bit x _ i 1 (by decide)] using h

/-- Arrival deadline for a band starting at distance d to the right of the
initial leftmost black cell. The two terms are the two potential Jen windows. -/
def deadline (d : Int) (T : Nat) : Nat :=
  let s := T+1
  let stop := s+1+(d+(s+1:Nat)).toNat
  stop+6+(d+(stop+6:Nat)).toNat+4

private theorem some_base (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ j<lo, x j=false) (T : Nat) :
    ∃ t, T≤t ∧ t≤deadline (i-lo) T ∧ ∃ j, base (row x t i) j := by
  let s := T+1
  let m := (i-lo+(s+1:Nat)).toNat
  let stop := s+1+m
  let n := (i-lo+(stop+6:Nat)).toNat
  let E := stop+6+n+4
  change ∃ t, T≤t ∧ t≤E ∧ ∃ j, base (row x t i) j
  classical
  apply Classical.byContradiction
  intro absent
  let g := fun t => row x t i
  have avoid (t : Nat) (lt : T≤t) (le : t≤E) : clean (g t) :=
    fun j h => absent ⟨t,lt,le,j,h⟩
  by_cases before : i-lo+(s+1:Nat) < 0
  · have zero (j:Nat) (hj:j≤2) : (g T).val.testBit j = false := by
      rw [show g T=row x T i by rfl,row_bit _ _ _ _ (by omega)]
      apply Rule30FiniteConfigs.evol_eq_false_of_lt left
      dsimp [s] at before; omega
    exact avoid T (by omega) (by dsimp [E,stop,s];omega) 0
      ⟨zero 0 (by decide),zero 1 (by decide),zero 2 (by decide)⟩
  have mEdge : i-(m:Int)=lo-(s+1:Nat) := by dsimp [m]; omega
  have nEdge : i-(n:Int)=lo-(stop+1+5:Nat) := by dsimp [n]; dsimp [stop] at *; omega
  have window (t:Nat) (ht:s≤t) (le:t+5≤E) :
      (late (g t) → wave (g (t+1))) ∧
      (wave (g t) → late (g t) ∧ phase (g (t+1))=(phase (g t)+1)%5) ∧
      (late (g t)=false → late (g (t+1))=false → pair (g t)=pair (g (t+1))) := by
    have a := trimmed x i T E avoid t (by dsimp [s] at *;omega) (by omega)
    have b := trimmed x i T E avoid (t+1) (by dsimp [s] at *;omega) (by omega)
    change core (row x (t+1) i)=true at b
    rw [row_step] at b
    simpa only [g,row_step x t i] using laws _ _ _ a b
  by_cases early : ∀ t,s≤t → t≤stop → late (g t)=false
  · apply no_lag x lo i edge left s 1 (by decide) m mEdge
    intro a ha
    have h := (window (s+a) (by omega) (by dsimp [E,stop];omega)).2.2
      (early _ (by omega) (by dsimp [stop];omega))
      (early _ (by omega) (by dsimp [stop];omega))
    simpa only [show s+a+1=s+1+a by omega] using h
  · simp only [Classical.not_forall,Bool.not_eq_false] at early
    obtain ⟨u,su,us,arrived⟩ := early
    have waveAfter : ∀ k, u+1+k+4≤E → wave (g (u+1+k)) := by
      intro k; induction k with
      | zero => intro hi; exact (window u su (by omega)).1 arrived
      | succ k ih =>
        intro hi; have h := window (u+1+k) (by omega) (by omega)
        exact h.1 ((h.2.1 (ih (by omega))).1)
    have inWave (t:Nat) (ht:u<t) (le:t+4≤E) : wave (g t) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show u+1≤t by omega)
      exact waveAfter _ le
    have inc (t:Nat) (ht:u<t) (le:t+5≤E) :
        phase (g (t+1))=(phase (g t)+1)%5 :=
      ((window t (by omega) le).2.1 (inWave t ht (by omega))).2
    have repeat5 (t:Nat) (ht:u<t) (le:t+9≤E) : pair (g t)=pair (g (t+5)) := by
      rw [phase_pair _ (inWave _ ht (by omega)),phase_pair _ (inWave _ (by omega) (by omega))]
      have h0 := inc t ht (by omega)
      have h1 := inc (t+1) (by omega) (by omega)
      have h2 := inc (t+2) (by omega) (by omega)
      have h3 := inc (t+3) (by omega) (by omega)
      have h4 := inc (t+4) (by omega) (by omega)
      have bound : ∀ r : Word, phase r < 5 := by decide +kernel
      have := bound (g t)
      change phase (g (t+2)) = _ at h1
      change phase (g (t+3)) = _ at h2
      change phase (g (t+4)) = _ at h3
      change phase (g (t+5)) = _ at h4
      rw [h4,h3,h2,h1,h0]
      congr 1; omega
    apply no_lag x lo i edge left (stop+1) 5 (by decide) n nEdge
    intro a ha
    have h := repeat5 (stop+1+a) (by omega) (by dsimp [E];omega)
    simpa only [show stop+1+a+5=stop+1+5+a by omega] using h

/-- A centred horizontal base 000 and the white tip one row later. -/
def Triangle (x : Int → Bool) (t : Nat) (j : Int) : Prop :=
  evol x t (j-1)=false ∧ evol x t j=false ∧ evol x t (j+1)=false ∧ evol x (t+1) j=false

/-- Some genuine two-row white triangle has its three-cell base inside
any prescribed seven-column band, in this time window. -/
theorem seven_triangle (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ j<lo, x j=false) (T : Nat) :
    ∃ t, T≤t ∧ t≤deadline (i-lo) T ∧ ∃ j : Int, i<j ∧ j<i+6 ∧ Triangle x t j := by
  obtain ⟨t,hT,hE,j,h0,h1,h2⟩ := some_base x lo i edge left T
  rw [row_bit _ _ _ _ (by have := j.isLt;omega)] at h0 h1 h2
  let c := i+(j.val:Int)+1
  have a : evol x t (c-1) = false := by simpa [c] using h0
  have b : evol x t c = false := by simpa [c,Int.add_assoc] using h1
  have d : evol x t (c+1) = false := by simpa [c,Int.add_assoc] using h2
  refine ⟨t,hT,hE,c,by dsimp [c];omega,by have := j.isLt;dsimp [c];omega,a,b,d,?_⟩
  change rule _ _ _ = false; rw [a,b,d];rfl

/-- The symmetric seven-site band has its triangle centre among -2,-1,0,1,2.
T dates the start of the base; the tip is one tick later. -/
theorem symmetric_window (T : Nat) (pos : 1≤T) :
    ∃ t, T≤t ∧ t≤4*T+15 ∧ ∃ j : Int, -2≤j ∧ j≤2 ∧ Triangle seed t j := by
  have edge : seed 0=true := by decide
  have left (j:Int) (hj:j<0) : seed j=false := by simp [seed,show j≠0 by omega]
  obtain ⟨t,hT,hE,j,lo,hi,h⟩ := seven_triangle seed 0 (-3) edge left T
  have bound : deadline (-3) T=4*T+15 := by dsimp [deadline]; omega
  exact ⟨t,hT,by simpa [bound] using hE,j,by omega,by omega,h⟩

/-- Infinitely many individually dated triangles, with disjoint witness windows.
By the end of the kth window these include at least k+1 different bases. -/
theorem disjoint_windows :
    ∃ t : Nat → Nat, ∃ j : Nat → Int, (∀ k, 7*4^k-6 ≤ t k ∧ t k ≤ 28*4^k-9 ∧
      -2≤j k ∧ j k≤2 ∧ Triangle seed (t k) (j k)) ∧
      ∀ k,t k+1<t (k+1) := by
  classical
  have h (k : Nat) := symmetric_window (7*4^k-6) (by have := Nat.one_le_pow k 4 (by decide); omega)
  let t := fun k => (h k).choose
  have ht (k:Nat) := (h k).choose_spec
  let j := fun k => (ht k).2.2.choose
  have lo (k:Nat) : 7*4^k-6 ≤ t k := (ht k).1
  have hi (k:Nat) : t k ≤ 4*(7*4^k-6)+15 := (ht k).2.1
  have loc (k:Nat) : -2≤j k ∧ j k≤2 ∧ Triangle seed (t k) (j k) := (ht k).2.2.choose_spec
  refine ⟨t,j,fun k => ⟨lo k,?_,loc k⟩,?_⟩
  · have h1 := hi k; have := Nat.one_le_pow k 4 (by decide); omega
  · intro k
    have h1 := hi k; have h2 := lo (k+1); rw [Nat.pow_succ] at h2
    have := Nat.one_le_pow k 4 (by decide); omega

/-- One fixed midpoint among the five interior sites has triangles cofinally. -/
theorem fixed_midpoint (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ j<lo, x j=false) :
    ∃ j : Fin 5, ∀ T, ∃ t≥T, Triangle x t (i+1+j.val) := by
  classical
  apply Classical.byContradiction
  intro absent
  have stops (j : Fin 5) : ∃ T, ∀ t≥T, ¬Triangle x t (i+1+j.val) := by
    have miss : ¬∀ T, ∃ t≥T, Triangle x t (i+1+j.val) := fun h => absent ⟨j,h⟩
    obtain ⟨T,h⟩ := Classical.not_forall.mp miss
    exact ⟨T,fun t ht tri => h ⟨t,ht,tri⟩⟩
  let stop := fun j => (stops j).choose
  let T := stop 0+stop 1+stop 2+stop 3+stop 4
  have late (j : Fin 5) : stop j≤T := by
    have all : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
    rcases all j with rfl|rfl|rfl|rfl|rfl <;> dsimp [T] <;> omega
  obtain ⟨t,lt,_,z,zlo,zhi,tri⟩ := seven_triangle x lo i edge left T
  let j : Fin 5 := ⟨(z-(i+1)).toNat,by omega⟩
  have site : i+1+(j.val:Int)=z := by dsimp [j];omega
  exact (stops j).choose_spec t (Nat.le_trans (late j) lt) (site ▸ tri)

/-- The triangle-base calendar at this same fixed site cannot have eventual
period two. Each occupied parity would cover both temporal colours with white. -/
theorem fixed_calendar_not_two (x : Int → Bool) (lo i : Int) (edge : x lo=true)
    (left : ∀ j<lo, x j=false) :
    ∃ j : Fin 5, (∀ T, ∃ t≥T, Triangle x t (i+1+j.val)) ∧
      ¬∃ A, ∀ t≥A, Triangle x t (i+1+j.val) ↔ Triangle x (t+2) (i+1+j.val) := by
  obtain ⟨j,cof⟩ := fixed_midpoint x lo i edge left
  refine ⟨j,cof,?_⟩
  rintro ⟨A,per⟩
  obtain ⟨s,late,tri⟩ := cof A
  have every (k : Nat) : Triangle x (s+2*k) (i+1+j.val) := by
    induction k with
    | zero => simpa using tri
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (per _ (by omega)).mp ih
  apply Rule30FiniteConfigs.no_column_eventually_constant edge left (i+1+j.val)
  refine ⟨s,false,fun t ht => ?_⟩
  let k := (t-s)/2
  have h := every k
  by_cases even : t=s+2*k
  · exact even ▸ h.2.1
  · have odd : t=s+2*k+1 := by dsimp [k] at *;omega
    exact odd ▸ h.2.2.2

end Rule30TriangleBand

import Ruliology.CellularAutomata.Rule30PeriodTwo
import EastRead

/-!
A finite clock window forces the same pair of observations to branch
at every western depth up to a prescribed one. The witnesses are actual
singleton rows. The left edge guarantees a difference. No free boundary
is inserted. All times in Split are absolute ages.
-/
namespace PhaseTwo.Forks
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

def Split (a b d : Nat) : Prop :=
  (∀ i : Nat, i < d → cell a (-(i:Int)) = cell b (-(i:Int))) ∧
  cell a (-(d:Int)) ≠ cell b (-(d:Int))

private theorem first {a b : Nat} (h : a < b) : ∃ d, d ≤ b ∧ Split a b d := by
  have step : ∀ n : Nat, cell a (-(n:Int)) ≠ cell b (-(n:Int)) →
      ∃ d, d ≤ n ∧ Split a b d := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro diff
      by_cases all : ∀ i : Nat, i<n → cell a (-(i:Int)) = cell b (-(i:Int))
      · exact ⟨n, Nat.le_refl _, all, diff⟩
      · obtain ⟨i,ne⟩ := Classical.not_forall.mp all
        have lt : i<n := Classical.byContradiction fun no => ne (fun p => (no p).elim)
        obtain ⟨d,le,r⟩ := ih i lt (fun eq => ne (fun _ => eq))
        exact ⟨d,by omega,r⟩
  apply step b
  rw [cell_eq_false_of_lt a _ (by omega),cell_left_edge]
  decide

private theorem link {a b i : Nat} (pos : 0<i)
    (mid : cell a (-(i:Int)) = cell b (-(i:Int)))
    (east : cell a (-((i-1:Nat):Int)) = cell b (-((i-1:Nat):Int))) :
    cell (a+1) (-(i:Int)) = cell (b+1) (-(i:Int)) ↔
    cell a (-((i+1:Nat):Int)) = cell b (-((i+1:Nat):Int)) := by
  have r : -(i:Int)+1 = -((i-1:Nat):Int) := by omega
  have l : -(i:Int)-1 = -((i+1:Nat):Int) := by omega
  simp only [cell,rule,r,l,mid,east]
  cases cell b (-(i:Int)) || cell b (-((i-1:Nat):Int)) <;> simp

theorem advance {a b d : Nat} (split : Split a b (d+1)) (pos : 0<d)
    (eq : cell (a+1) 0 = cell (b+1) 0) : Split (a+1) (b+1) d := by
  constructor
  · intro i hi
    by_cases z : i=0
    · simpa [z] using eq
    exact (link (by omega : 0<i) (split.1 i (by omega))
      (split.1 (i-1) (by omega))).mpr (split.1 _ (by omega))
  · exact fun h => split.2 ((link pos (split.1 d (by omega))
      (split.1 (d-1) (by omega))).mp h)

theorem meeting {a b : Nat} (split : Split a b 1)
    (eq : cell (a+1) 0 = cell (b+1) 0) :
    cell a 0 = false ∧ cell a 1 ≠ cell b 1 := by
  have mid : cell a 0 = cell b 0 := split.1 0 (by decide)
  have ne : cell a (-1) ≠ cell b (-1) := split.2
  change rule (cell a (-1)) (cell a 0) (cell a 1) =
    rule (cell b (-1)) (cell b 0) (cell b 1) at eq
  rw [← mid] at eq
  revert ne eq
  cases cell a (-1) <;> cases cell b (-1) <;> cases cell a 0 <;>
    cases cell a 1 <;> cases cell b 1 <;> decide

/-- Two matching centre traces carry the first western difference rightwards
one cell per tick. The only escape is an opposite change on the east at white. -/
theorem countdown {a b d : Nat} (h : Split a b d)
    (same : ∀ j, j ≤ d → cell (a+j) 0 = cell (b+j) 0) :
    (∀ j, j < d → Split (a+j) (b+j) (d-j)) ∧
    cell (a+(d-1)) 0 = false ∧ cell (a+(d-1)) 1 ≠ cell (b+(d-1)) 1 := by
  have pos : 0<d := by
    apply Classical.byContradiction
    intro z
    have zero : d=0 := by omega
    subst d
    exact h.2 (same 0 (by omega))
  have steps : ∀ j, j<d → Split (a+j) (b+j) (d-j) := by
    intro j
    induction j with
    | zero => simpa using fun _ : 0<d => h
    | succ j ih =>
      intro lt
      have prev := ih (by omega)
      rw [show d-j=d-(j+1)+1 by omega] at prev
      exact advance prev (by omega) (same (j+1) (by omega))
  have last := steps (d-1) (by omega)
  rw [show d-(d-1)=1 by omega] at last
  exact ⟨steps,meeting last (same (d-1+1) (by omega))⟩

def Clock (T E : Nat) : Prop :=
  ∀ t, T ≤ t → t ≤ E → cell t 0 = decide ((t-T)%2=0)

/-- A split exactly d steps west forces a white on its arrival at site −1. -/
theorem parity {T E a b d : Nat} (h : Clock T E) (ha : T≤a) (lt : a<b)
    (phase : (a-T)%2=(b-T)%2) (le : b+d≤E) (s : Split a b d) :
    0<d ∧ (a-T+d)%2=0 ∧ (∀ j, j<d → Split (a+j) (b+j) (d-j)) ∧
    cell (a+(d-1)) 1 ≠ cell (b+(d-1)) 1 := by
  have same (j : Nat) (l : j≤d) : cell (a+j) 0 = cell (b+j) 0 := by
    rw [h _ (by omega) (by omega),h _ (by omega) (by omega),
      show (a+j-T)%2=(b+j-T)%2 by omega]
  have pos : 0<d := by
    by_cases z : d=0
    · subst d; exact False.elim (s.2 (same 0 (by omega)))
    · omega
  obtain ⟨steps,white,east⟩ := countdown s same
  rw [h _ (by omega) (by omega),decide_eq_false_iff_not] at white
  exact ⟨pos,by omega,steps,east⟩

private def word (a m : Nat) :=
  (List.range m).map (fun i => cell a (-((2*(i+1):Nat):Int)))

private theorem hit {a b m i : Nat} (same : word a m = word b m) (lt : i < m) :
    cell a (-((2*(i+1):Nat):Int)) = cell b (-((2*(i+1):Nat):Int)) := by
  have eq := congrArg (fun l : List Bool => l[i]?) same
  simpa [word,List.getElem?_map,List.getElem?_eq_getElem,lt] using eq

/-- The end age up to which the clock is tested. -/
def deadline (T p m : Nat) := 2*(T+2*p*2^m)

/-- Look at 2^m+1 black-phase starts in steps of 2p. Two actual rows
have the same m even-depth readings. The first difference must then
sweep through every depth 2m+2 down to 1, ending in a split at +1 too.
The same two ages, advanced together, work for the whole sweep. -/
theorem sweep (T p m : Nat) (pos : 0<p) (clock : Clock T (deadline T p m)) :
    ∃ a b d, T≤a ∧ a<b ∧ b≤T+2*p*2^m ∧ (a-T)%2=0 ∧ (b-T)%2=0 ∧
      (∃ q, b=a+2*p*q) ∧ 2*m+2≤d ∧ d≤b ∧ d%2=0 ∧
      (∀ j, j<d → Split (a+j) (b+j) (d-j)) ∧
      cell (a+(d-1)) 1 ≠ cell (b+(d-1)) 1 := by
  obtain ⟨i,j,lt,le,eq⟩ := pigeonhole m (fun i => word (T+2*p*i) m)
    (fun i => by simp [word])
  let a := T+2*p*i
  let b := T+2*p*j
  have later : a < b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (by omega : 0<2*p)) T
  have within : b ≤ T+2*p*2^m := Nat.add_le_add_left (Nat.mul_le_mul_left _ le) T
  have start : T ≤ a := Nat.le_add_right _ _
  have pa : (a-T)%2=0 := by dsimp [a]; rw [Nat.mul_assoc]; omega
  have pb : (b-T)%2=0 := by dsimp [b]; rw [Nat.mul_assoc]; omega
  obtain ⟨d,bd,split⟩ := first later
  obtain ⟨hd,even,steps,east⟩ :=
    parity clock start later (pa.trans pb.symm) (by unfold deadline; omega) split
  have wide : 2*m+2≤d := by
    by_cases small : d≤2*m+1
    · let k := d/2-1
      have x : 2*(k+1)=d := by dsimp [k]; omega
      have no := hit (a:=a) (b:=b) (m:=m) (i:=k) eq (by omega)
      rw [x] at no
      exact False.elim (split.2 no)
    · omega
  refine ⟨a,b,d,start,later,within,pa,pb,⟨j-i,?_⟩,wide,bd,by omega,steps,east⟩
  dsimp [a,b]
  rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le (by omega : i≤j)]

/-- If two +1 readings split at the end of an alternating sweep then
the eastern +2 drops also split. The two prior samples suffice. -/
theorem paired_drop {T E u v : Nat} (clock : Clock T E)
    (lo : T≤u) (lt : u<v) (hi : v+4≤E) (pu : (u-T)%2=0) (pv : (v-T)%2=0)
    (ne : cell (u+3) 1 ≠ cell (v+3) 1) :
    EastRead.drop2 u ≠ EastRead.drop2 v ∧
    cell (u+2) (-2) ≠ cell (v+2) (-2) := by
  have link (t : Nat) (a : T≤t) (b : t+4≤E) (even : (t-T)%2=0) :=
    EastRead.links (t:=t) (by rw [clock t a (by omega),decide_eq_true even])
      (by rw [clock _ (by omega) (by omega),decide_eq_false (by omega)])
      (by rw [clock _ (by omega) (by omega),decide_eq_true (by omega)])
      (by rw [clock _ (by omega) (by omega),decide_eq_false (by omega)])
      (by rw [clock _ (by omega) (by omega),decide_eq_true (by omega)])
  have x := link u lo (by omega) pu
  have y := link v (by omega) hi pv
  rw [x.2.2,y.2.2] at ne
  rw [x.1,y.1]
  exact ⟨ne,ne⟩

/-- Everything strictly inside the first-arrival diagonal on the west,
including the centre. Padding makes its shape independent of the age. -/
def inside (d t j i : Nat) : Bool :=
  if j+i<d then cell (t+j) (-(i:Int)) else false

/-- A target may be corrected by any function on the entire interior. -/
def reading (d : Nat) (F : (Nat → Nat → Bool) → Bool) (t : Nat) : Bool :=
  xor (cell t (-(d:Int))) (F (inside d t))

def Alternates (T : Nat) : Prop :=
  ∀ k, cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false

private theorem shifted {T : Nat} (alt : Alternates T) (s E : Nat) : Clock (T+2*s) E := by
  intro t lo _
  rcases Nat.mod_two_eq_zero_or_one (t-(T+2*s)) with h | h
  · rw [decide_eq_true h, show t=T+2*((t-T)/2) by omega]
    exact (alt _).1
  · rw [decide_eq_false (by omega : ¬(t-(T+2*s))%2=0),show t=T+2*((t-T)/2)+1 by omega]
    exact (alt _).2

/-- At every positive depth and every prescribed lag modulus there are
arbitrarily late pairs in the same residue, with equal whole interiors,
opposite target bits, and opposite eastern bits at the predicted tick. -/
theorem branches {T : Nat} (alt : Alternates T) (d p S : Nat) (hd : 0<d) (hp : 0<p) :
    ∃ a b, T+2*S≤a ∧ a<b ∧ (∃ q, b=a+2*p*q) ∧ (a-T)%2=d%2 ∧
      inside d a = inside d b ∧ cell a (-(d:Int)) ≠ cell b (-(d:Int)) ∧
      cell (a+(d-1)) 1 ≠ cell (b+(d-1)) 1 := by
  obtain ⟨a,b,w,lo,lt,_,pa,_,⟨q,lag⟩,wide,_,even,steps,last⟩ :=
    sweep (T+2*S) p d hp (shifted alt S _)
  let k := w-d
  refine ⟨a+k,b+k,by omega,by omega,⟨q,by omega⟩,by dsimp [k]; omega,?_,?_,?_⟩
  · funext j i
    unfold inside
    split
    · have s := steps (k+j) (by dsimp [k]; omega)
      rw [Nat.add_assoc,Nat.add_assoc b]
      exact s.1 i (by dsimp [k]; omega)
    · rfl
  · have s := steps k (by dsimp [k]; omega)
    rw [show w-k=d by dsimp [k]; omega] at s
    exact s.2
  · rwa [show a+k+(d-1)=a+(w-1) by dsimp [k]; omega,
      show b+k+(d-1)=b+(w-1) by dsimp [k]; omega]

/-- No predictor on the inner triangle can even leave a periodic error
sequence on the aligned phase, regardless of the proposed period. -/
theorem residual_aperiodic {T : Nat} (alt : Alternates T) {d : Nat} (hd : 0<d)
    (F : (Nat → Nat → Bool) → Bool) :
    ¬ EventuallyPeriodic (fun n => reading d F (T+2*n+d%2)) := by
  rintro ⟨S,p,pos,per⟩
  obtain ⟨a,b,lo,_,⟨q,lag⟩,ph,same,ne,_⟩ := branches alt d p S hd pos
  let n := (a-T)/2
  have x : T+2*n+d%2=a := by dsimp [n]; omega
  have y : T+2*(n+q*p)+d%2=b := by
    rw [Nat.mul_add,Nat.mul_comm q,Nat.mul_assoc 2 p q |>.symm]
    omega
  have e := periodic_mul (f:=fun k => reading d F (T+2*k+d%2)) per q n (by dsimp [n]; omega)
  rw [x,y] at e
  unfold reading at e
  rw [same] at e
  cases bit : F (inside d b) <;> simp [bit] at e <;> exact ne e.symm

/-- One eventually periodic error trace on each possible clock alignment
excludes eventual period two, even if the two tests use different sites. -/
theorem exclude (links : ∀ T : Nat, ∃ d : Nat, 0<d ∧
    ∃ F : (Nat → Nat → Bool) → Bool,
      EventuallyPeriodic (fun n => reading d F (T+2*n+d%2))) :
    ¬ ∃ t₀, ∀ t, t₀≤t → center (t+2)=center t := by
  rintro ⟨t₀,per⟩
  obtain ⟨T,h⟩ := Rule30PeriodTwo.normalize per
  obtain ⟨_,hd,F,p⟩ := links T
  exact residual_aperiodic h hd F p

end PhaseTwo.Forks

module

public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# Observing a white tick from a western site at an earlier date

Write B for the western neighbour of the centre. At depth d, the
sideways inversion formula is triangular in the B readings. The
newest reading, d−1 ticks later, enters once by XOR. Consequently
one can sample a western site only when the *future* centre tick is
white, provided the first d−1 values of B are known. Even the choice
of site may vary from tick to tick.

The proof uses Rule30Jen.cell_left and the moving edge, as in the
finite-window argument of Rule30MaskedJen. The neighbour pair in
delayedWitness has the same local source as the mirror identity in
Rule30DyadicSeparation. Here we extend it through every depth up to
the first disagreement and bound the resulting common lag.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30Prize

private abbrev atDepth (t d : Nat) := cell t (-(d : Int))

private theorem backStep (t n : Nat) : atDepth t (n+2) =
    (atDepth (t+1) (n+1) ^^ (atDepth t (n+1) || atDepth t n)) := by
  unfold atDepth
  rw [show -(↑(n+2 : Nat) : Int) = -(↑(n+1 : Nat) : Int)-1 by omega, cell_left t,
      show -(↑(n+1 : Nat) : Int)+1 = -(n:Int) by omega]

private theorem matching (t u n : Nat)
    (centerEq : ∀ i ≤ n, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i ≤ n, cell (t+i) (-1) = cell (u+i) (-1)) :
    atDepth t n = atDepth u n ∧ atDepth t (n+1) = atDepth u (n+1) := by
  induction n generalizing t u with
  | zero => exact ⟨centerEq 0 (by omega),westEq 0 (by omega)⟩
  | succ n ih =>
    have a := ih t u (fun i hi => centerEq i (by omega)) (fun i hi => westEq i (by omega))
    have b := ih (t+1) (u+1)
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact westEq _ (by omega))
    refine ⟨a.2,?_⟩
    rw [backStep,backStep,a.1,a.2,b.2]

private theorem newest (t u n : Nat)
    (centerEq : ∀ i < n, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < n, cell (t+i) (-1) = cell (u+i) (-1)) :
    (atDepth t (n+1) ^^ atDepth u (n+1)) =
      (cell (t+n) (-1) ^^ cell (u+n) (-1)) := by
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    have a := matching t u n (fun i hi => centerEq i (by omega))
      (fun i hi => westEq i (by omega))
    have b := ih (t+1) (u+1)
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
      (fun i hi => by rw [Nat.add_assoc,Nat.add_assoc]; exact westEq _ (by omega))
    have cancel : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide
    rw [backStep,backStep,a.1,a.2,cancel,b,
      show t+1+n=t+n.succ by omega,show u+1+n=u+n.succ by omega]

/-- Agreement at all earlier dates makes the XOR at depth d exactly
the XOR at the western neighbour d−1 ticks later. -/
theorem delayedXor (t u d : Nat) (hd : 0 < d)
    (centerEq : ∀ i < d-1, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < d-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    (cell t (-(d:Int)) ^^ cell u (-(d:Int))) =
      (cell (t+(d-1)) (-1) ^^ cell (u+(d-1)) (-1)) := by
  have e := newest t u (d-1) centerEq westEq
  rwa [show d-1+1=d by omega] at e

/-- Equivalently, either pair of sites agrees exactly when the other does. -/
theorem delayed (t u d : Nat) (hd : 0 < d)
    (centerEq : ∀ i < d-1, cell (t+i) 0 = cell (u+i) 0)
    (westEq : ∀ i < d-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    cell t (-(d:Int)) = cell u (-(d:Int)) ↔
      cell (t+(d-1)) (-1) = cell (u+(d-1)) (-1) := by
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a=b ↔ c=d) from by decide)
    _ _ _ _ (delayedXor t u d hd centerEq westEq)

/-- For each white date i, a single matching observation anywhere on
the backward diagonal from (i,−1) suffices. Black dates need no observation. -/
theorem delayedCover (t u L : Nat)
    (centerEq : ∀ i < L, cell (t+i) 0 = cell (u+i) 0)
    (read : ∀ i, i+1 < L → cell (t+i) 0 = false →
      ∃ j ≤ i, cell (t+j) (-(↑(i-j+1 : Nat) : Int)) =
        cell (u+j) (-(↑(i-j+1 : Nat) : Int))) :
    ∀ i, i+1 < L → cell (t+i) (-1) = cell (u+i) (-1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    cases c : cell (t+i) 0 with
    | true =>
      change cell (t+i) (0-1) = cell (u+i) (0-1)
      rw [cell_left _ 0,cell_left _ 0,← centerEq i (by omega),c,
        Bool.true_or,Bool.true_or,Nat.add_assoc,Nat.add_assoc,centerEq (i+1) hi]
    | false =>
      obtain ⟨j,hj,eq⟩ := read i hi c
      have e := (delayed (t+j) (u+j) (i-j+1) (by omega)
        (fun k hk => by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega))
        (fun k hk => by rw [Nat.add_assoc,Nat.add_assoc]; exact ih _ (by omega) (by omega))).mp eq
      rwa [show t+j+(i-j+1-1)=t+i by omega,show u+j+(i-j+1-1)=u+i by omega] at e

/-- At a fixed depth d, first supply d−1 western neighbour readings.
Then use column −d only when the centre d−1 ticks later is white.
The last centre date serves to resolve a possible preceding black. -/
theorem delayedWhite (t u L d : Nat) (hd : 0 < d)
    (centerEq : ∀ i < L, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < d-1, cell (t+i) (-1) = cell (u+i) (-1))
    (read : ∀ i, i+d < L → cell (t+i+(d-1)) 0 = false →
      cell (t+i) (-(d:Int)) = cell (u+i) (-(d:Int))) :
    ∀ i, i+1 < L → cell (t+i) (-1) = cell (u+i) (-1) := by
  apply delayedCover t u L centerEq
  intro i hi white
  by_cases early : i < d-1
  · refine ⟨i,Nat.le_refl _,?_⟩
    rw [Nat.sub_self]
    exact initial _ early
  refine ⟨i-(d-1),by omega,?_⟩
  rw [show i-(i-(d-1))+1=d by omega]
  exact read _ (by omega) (by rwa [show t+(i-(d-1))+(d-1)=t+i by omega])

private theorem firstSplit (t u n : Nat) :
    (∀ i < n, cell (t+i) (-1) = cell (u+i) (-1)) ∨
    ∃ i < n, cell (t+i) (-1) ≠ cell (u+i) (-1) ∧
      ∀ j < i, cell (t+j) (-1) = cell (u+j) (-1) := by
  induction n with
  | zero => exact Or.inl (fun _ h => by omega)
  | succ n ih =>
    rcases ih with agree | ⟨i,hi,split,prior⟩
    · by_cases eq : cell (t+n) (-1) = cell (u+n) (-1)
      · left
        intro i hi
        by_cases last : i = n
        · exact last ▸ eq
        · exact agree _ (by omega)
      · exact Or.inr ⟨n,by omega,eq,agree⟩
    · exact Or.inr ⟨i,by omega,split,prior⟩

private theorem mirrorSplit (a b : Nat) (same : cell a 0 = cell b 0)
    (next : cell (a+1) 0 = cell (b+1) 0) (split : cell a (-1) ≠ cell b (-1)) :
    cell a 0 = false ∧ cell a 1 ≠ cell b 1 := by
  have localRule : ∀ w x y v z p : Bool, x=z → rule w x y = rule v z p →
      w ≠ v → x=false ∧ y ≠ p := by decide +kernel
  exact localRule _ _ (cell a 1) _ _ (cell b 1) same next split

/-- The first disagreement at the western neighbour lies on a white
tick and forces a flip along its entire backward diagonal, including
at least D sites when the first D−1 neighbour readings matched.
The later moving edge bounds the waiting time. -/
theorem delayedWitness (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧ cell (t+i) 1 ≠ cell (u+i) 1 ∧
      ∀ d : Nat, 0 < d → d ≤ i+1 →
        cell (t+i-(d-1)) (-(d:Int)) ≠ cell (u+i-(d-1)) (-(d:Int)) := by
  rcases firstSplit t u u with agree | ⟨i,hi,split,prior⟩
  · have e := (matching t u (u-1) (fun j hj => centerEq _ (by omega))
      (fun j hj => agree _ (by omega))).2
    rw [show u-1+1=u by omega] at e
    unfold atDepth at e
    rw [cell_left_edge, cell_eq_false_of_lt t _ (by omega)] at e
    contradiction
  · have late : D ≤ i+1 := by
      by_cases h : i < D-1
      · exact (split (initial i h)).elim
      · omega
    have m := mirrorSplit (t+i) (u+i) (centerEq _ (by omega))
      (by rw [Nat.add_assoc,Nat.add_assoc]; exact centerEq _ (by omega)) split
    refine ⟨i,hi,late,m.1,m.2,?_⟩
    intro d hd le eq
    have e := (delayed (t+i-(d-1)) (u+i-(d-1)) d hd
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact centerEq _ (by omega))
      (fun j hj => by
        rw [show t+i-(d-1)+j=t+(i-(d-1)+j) by omega,
          show u+i-(d-1)+j=u+(i-(d-1)+j) by omega]
        exact prior _ (by omega))).mp eq
    rw [show t+i-(d-1)+(d-1)=t+i by omega,show u+i-(d-1)+(d-1)=u+i by omega] at e
    exact split e

/-- Only the white positions in the D−1 initial dates cost a bit. -/
def delayedPrefix (S D : Nat) : List Nat :=
  (List.range (D-1)).filter fun i => !cell (S+i) 0

theorem delayedPrefix_le (S D : Nat) : (delayedPrefix S D).length ≤ D-1 := by
  simpa only [delayedPrefix,List.length_range] using
    List.length_filter_le (fun i => !cell (S+i) 0) (List.range (D-1))

/-- Under a proposed period P, one lag kP flips +1 and the full
backward diagonal of D sites at a common white endpoint. The lag
multiplier k is at most 2^w, where w counts white dates in the first
D−1 ticks of the test. All dates observed are at least S. -/
theorem simultaneousLag {T P : Nat} (hp : 0 < P)
    (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (S D : Nat) (hs : T ≤ S) (hd : 0 < D) :
    ∃ v k : Nat, S+(D-1) ≤ v ∧ v < 2*(S+2^(delayedPrefix S D).length*P) ∧
      0 < k ∧ k ≤ 2^(delayedPrefix S D).length ∧
      cell v 0 = false ∧ cell v 1 ≠ cell (v+k*P) 1 ∧
      ∀ d : Nat, 0 < d → d ≤ D →
        cell (v-(d-1)) (-(d:Int)) ≠ cell (v-(d-1)+k*P) (-(d:Int)) := by
  let code (j : Nat) := (delayedPrefix S D).map (fun i => cell (S+j*P+i) (-1))
  have hlen (j : Nat) : (code j).length = (delayedPrefix S D).length := by simp [code]
  obtain ⟨m,n,lt,hn,e⟩ := pigeonhole _ code hlen
  have fixed (j i : Nat) : cell (S+j*P+i) 0 = cell (S+i) 0 := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f := fun t => cell t 0) per j _ (by omega)
  have eq (i : Nat) : cell (S+m*P+i) 0 = cell (S+n*P+i) 0 :=
    (fixed _ _).trans (fixed _ _).symm
  have ini (i : Nat) (hi : i < D-1) : cell (S+m*P+i) (-1) = cell (S+n*P+i) (-1) := by
    cases c : cell (S+i) 0 with
    | false =>
      unfold code at e
      exact List.map_inj_left.mp e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [c]⟩)
    | true =>
      have h := (fixed m i).trans c
      have g := (fixed n i).trans c
      change cell (S+m*P+i) (0-1) = cell (S+n*P+i) (0-1)
      rw [cell_left _ 0,cell_left _ 0,h,g,Bool.true_or,Bool.true_or,
        Nat.add_assoc (S+m*P),Nat.add_assoc (S+n*P),eq (i+1)]
  have gap := Nat.mul_lt_mul_of_pos_right lt hp
  obtain ⟨i,hi,late,white,east,west⟩ := delayedWitness (S+m*P) (S+n*P) D
    (by omega) (fun i _ => eq i) ini
  have maxGap := Nat.mul_le_mul_right P hn
  have add : m*P+(n-m)*P=n*P := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  refine ⟨S+m*P+i,n-m,by omega,by omega,by omega,by omega,white,?_,?_⟩
  · rwa [show S+m*P+i+(n-m)*P=S+n*P+i by omega]
  · intro d pos le
    rw [show S+m*P+i-(d-1)+(n-m)*P=S+n*P+i-(d-1) by omega]
    exact west d pos (by omega)

/-- The only observed site is −d. It is masked unless the centre
d−1 ticks later is white. -/
def delayedMask (d t : Nat) : Bool := cell (t+(d-1)) 0 || cell t (-(d:Int))

/-- Every fixed depth remains aperiodic on this shifted mask if the
centre is eventually periodic. -/
theorem delayedAperiodic (d : Nat) (hd : 0 < d)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (delayedMask d) := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨v,k,late,_,_,_,white,_,west⟩ := simultaneousLag hp per T d (Nat.le_refl T) hd
  have m := periodic_mul mask k (v-(d-1)) (by omega)
  have c := periodic_mul (f := fun t => cell t 0) per k v (by omega)
  unfold delayedMask at m
  rw [show v-(d-1)+k*P+(d-1)=v+k*P by omega,show v-(d-1)+(d-1)=v by omega,
    c,white,Bool.false_or,Bool.false_or] at m
  exact west d hd (Nat.le_refl d) m.symm

end Ruliology.CellularAutomata.Rule30Entry

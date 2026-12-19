module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Simultaneous diagonal reversals in Rule 30

At time v read site +1 and the western sites −d at times v−d+1, with 1 ≤ d ≤ D. Only use the
record on white centre ticks.

* `decodeTriangle` recovers the entire western triangle from a centre
  window and one common self-dual report per nonterminal white tick.
  Depth may vary. This part holds for arbitrary histories, even with a
  free eastern input. At fixed depth, `decodeFixed` uses a short initial
  western history. For any fixed observer, `decodes_iff_localTest`
  characterizes lossless decoding by a single test on D+1 dates.
  Equivalently, self-duality is necessary and sufficient on the
  realizable white records alone (`decodes_iff_whiteDual`).
* For full Rule 30 histories, `skipEast` and `decodeSkipping` let the
  decoder omit some white readings based on information already known.
  Even after those omissions a fixed self-dual report cannot be eventually
  periodic if the single-seed centre repeats (`reducedAperiodic`).
* For the single seed at the origin, `alignedWitness` complements the entire record at a common offset of two
  equal centre windows whose initial D−1 western neighbour readings agree.
  Every self-dual Boolean function of the record separates those dates.
* `alignedAge` identifies the starting time among the first L ages using
  L centre ticks, those initial readings and one common self-dual function
  per eligible white tick. Under an eventual centre period, every fixed
  such function gives a non-eventually-periodic masked stream
  (`alignedAperiodic`).
* `everyDifferenceSet` bounds the lag needed for simultaneous reversals.
  For w ≥ d and p ≥ d ≥ 1, given at most K western histories of length w on the specified phases,
  any K distinct cycle offsets include a difference giving arbitrarily late
  reversals through depth w+1. See `Cap` for the phase and width conditions.
* `prescribed` works at every positive period lag through depth twice the
  period if the western neighbour is fixed on all but one phase.

The proof uses the inverse rule and moving left edge from Rule30Jen,
as in Rule30MaskedJen's finite-window argument. The neighbour disagreement
uses the mirror identity underlying Rule30DyadicSeparation. The top-edge
flip also occurs in Rule30DrivenLeft.L_neg_flip_of_col_neg1_top_flip,
and Rule30WesternReferences treats first differences of western words.
Here all accessible depths and all self-dual readings change together.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-! ## Delayed observations and the first disagreement -/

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

/-! ## Self-dual readings -/

/-- Coordinate zero is eastern. For d ≥ 1 use site −d at date v−d+1.
The separation theorems use only dates v ≥ D−1. -/
def historyAligned (x : Nat → Int → Bool) (D v : Nat) (d : Fin (D+1)) : Bool :=
  if d.val = 0 then x v 1 else x (v-(d.val-1)) (-(d.val : Int))

/-- The aligned record in the single-seed orbit. -/
abbrev aligned := historyAligned cell

abbrev AlignedReadout (D : Nat) := (Fin (D+1) → Bool) → Bool

/-- Complementing all inputs complements the output. -/
def SelfDual {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x, F (fun j => !x j) = !F x

/-! ## Decoding a western triangle without a seed assumption

For this section only, x and y can be any two histories. We impose
the rule only west of and at zero and only on steps inside the given
windows. In particular their two eastern inputs may vary arbitrarily.
-/

/-- Validity of a left half history on L dates with a free eastern input. -/
def History (L : Nat) (x : Nat → Int → Bool) : Prop :=
  ∀ t, t+1 < L → ∀ p ≤ (0 : Int), x (t+1) p = rule (x t (p-1)) (x t p) (x t (p+1))

section Windows
variable {x y : Nat → Int → Bool} {L : Nat} (hx : History L x) (hy : History L y)
include hx hy

/-- Given agreement on the earlier diagonals, every western coordinate
of the next diagonal carries the same agreement bit as its endpoint. -/
private theorem transported (i : Nat) (hi : i+1 < L)
    (prior : ∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int))) :
    ∀ d t : Nat, t+d=i →
      (x t (-(↑(d+1 : Nat) : Int)) = y t (-(↑(d+1 : Nat) : Int)) ↔
        x i (-1) = y i (-1)) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [show t=i by omega]
    rfl
  | succ d ih =>
    intro t ht
    have a := prior t (d+1) (by omega)
    have b := prior t d (by omega)
    rw [← ih (t+1) (by omega), hx _ (by omega) _ (by omega), hy _ (by omega) _ (by omega),
      show -(↑(d+1 : Nat) : Int)-1 = -(↑(d+1+1 : Nat) : Int) by omega,
      show -(↑(d+1 : Nat) : Int)+1 = -(d:Int) by omega, a, b]
    exact (by decide : ∀ l r c e : Bool, l = r ↔ rule l c e = rule r c e) _ _ _ _

private theorem decodeByStep
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (step : ∀ i, i+1 < L →
      (∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int))) →
      x i 0 = false → x i 1 ≠ y i 1 → x i (-1) ≠ y i (-1) → False) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  have grow : ∀ n < L, ∀ t d : Nat, t+d ≤ n → x t (-(d : Int)) = y t (-(d : Int)) := by
    intro n
    induction n with
    | zero =>
      intro hn t d h
      rw [show d=0 by omega]
      exact centerEq t (by omega)
    | succ i ih =>
      intro hi
      have prior := ih (by omega)
      have same := transported hx hy i hi prior
      have w : x i (-1) = y i (-1) := by
        apply Classical.byContradiction
        intro diff
        have nxt := centerEq (i+1) hi
        rw [hx i hi 0 (by omega),hy i hi 0 (by omega)] at nxt
        have localRule : ∀ a b c u v w : Bool, b=v → rule a b c = rule u v w →
            a≠u → b=false ∧ c≠w := by decide
        obtain ⟨white,east⟩ := localRule _ _ (x i 1) _ _ (y i 1)
          (centerEq i (by omega)) nxt diff
        exact step i hi prior white east diff
      intro t d h
      cases d with
      | zero => exact centerEq t (by omega)
      | succ d =>
        by_cases e : t+d=i
        · exact (same d t e).mpr w
        exact prior t (d+1) (by omega)
  exact fun t d h => grow _ h t d (Nat.le_refl _)

private theorem historyReverse (i : Nat) (hi : i+1 < L)
    (prior : ∀ t d : Nat, t+d ≤ i → x t (-(d : Int)) = y t (-(d : Int)))
    (east : x i 1 ≠ y i 1) (diff : x i (-1) ≠ y i (-1)) (D : Nat) (bound : D ≤ i+1) :
    historyAligned y D i = fun j => !historyAligned x D i j := by
  have same := transported hx hy i hi prior
  funext j
  have neg : ∀ a b : Bool, a ≠ b → b = !a := by decide
  unfold historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact neg _ _ east
  rw [ite_eq_right z,ite_eq_right z]
  apply neg
  intro e
  apply diff
  apply (same (j.val-1) (i-(j.val-1)) (by omega)).mp
  rwa [show j.val-1+1=j.val by omega]

/-- No initial western readings are required when the depth can start
at one and grow by using only available dates. The two histories need
only agree on one common self-dual report at each eligible white tick.
Depth and report can both change from tick to tick. -/
theorem decodeTriangle
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (read : ∀ i, i+1 < L → x i 0 = false →
      ∃ D : Nat, 0 < D ∧ D ≤ i+1 ∧ ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  apply decodeByStep hx hy centerEq
  intro i hi prior white east diff
  obtain ⟨D,_,bound,F,dual,eq⟩ := read i hi white
  have flip := historyReverse hx hy i hi prior east diff D bound
  rw [flip,dual] at eq
  exact (by decide : ∀ b : Bool, b ≠ !b) _ eq

/-- For fixed depth D, the first D−1 western readings suffice to start
the same decoder. A fixed D may be used with different functions on
different white ticks. -/
theorem decodeFixed {D : Nat} (hd : 0 < D)
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (initial : ∀ i < D-1, i+1 < L → x i (-1) = y i (-1))
    (read : ∀ i, D ≤ i+1 → i+1 < L → x i 0 = false →
      ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  apply decodeTriangle hx hy centerEq
  intro i hi white
  by_cases e : D ≤ i+1
  · exact ⟨D,hd,e,read i e hi white⟩
  exact ⟨1,by omega,by omega,(fun z => z ⟨1,by decide⟩),fun _ => rfl,initial i (by omega) hi⟩

end Windows

/-! ## An exact fixed-observer test -/

/-- On D+1 consecutive dates, the final readable offset is D−1.
If it is white, matching the report there and the preceding D−1 western
bits, together with all D+1 centre bits, must determine the last west bit. -/
def LocalTest {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x y, History (D+1) x → History (D+1) y →
    (∀ i < D+1, x i 0 = y i 0) →
    (∀ i < D-1, x i (-1) = y i (-1)) →
    x (D-1) 0 = false →
    F (historyAligned x D (D-1)) = F (historyAligned y D (D-1)) →
    x (D-1) (-1) = y (D-1) (-1)

/-- Lossless on arbitrary window lengths. Even the startup readings
are needed only on nonterminal dates within the window. -/
def Decodes {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ (L : Nat) x y, History L x → History L y →
    (∀ i < L, x i 0 = y i 0) →
    (∀ i < D-1, i+1 < L → x i (-1) = y i (-1)) →
    (∀ i, D ≤ i+1 → i+1 < L → x i 0 = false →
      F (historyAligned x D i) = F (historyAligned y D i)) →
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int))

private theorem shiftRecord (x : Nat → Int → Bool) (D s : Nat) :
    historyAligned (fun j => x (s+j)) D (D-1) = historyAligned x D (s+(D-1)) := by
  funext j
  simp only [historyAligned]
  rw [show s + (D-1-(j.val-1)) = s+(D-1)-(j.val-1) by omega]

/-- A fixed observer need only pass the test on D+1 dates.
No self-duality assumption is required in either direction. -/
theorem decodes_iff_localTest {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Decodes F ↔ LocalTest F := by
  constructor
  · intro h x y hx hy centerEq initial white eq
    have one := h (D+1) x y hx hy centerEq (fun i hi _ => initial i hi)
      (fun i late hi _ => by rwa [show i=D-1 by omega])
    exact one (D-1) 1 (by omega)
  · intro h L x y hx hy centerEq initial read
    apply decodeByStep hx hy centerEq
    intro i hi prior white _ diff
    apply diff
    by_cases early : i < D-1
    · exact initial i early hi
    let s := i-(D-1)
    have ends : s+(D-1) = i := by omega
    have shift : ∀ z, History L z → History (D+1) (fun t => z (s+t)) := by
      intro z hz t ht p hp
      exact hz (s+t) (by omega) p hp
    have last := h _ _ (shift x hx) (shift y hy)
      (fun j hj => centerEq (s+j) (by omega))
      (fun j hj => prior (s+j) 1 (by omega))
      (by simpa only [ends] using white)
      (by rw [shiftRecord,shiftRecord,ends]; exact read i (by omega) hi white)
    simpa only [ends] using last

/-- Self-duality is a sufficient algebraic certificate for the window test. -/
theorem SelfDual.localTest {D : Nat} {F : AlignedReadout D} (dual : SelfDual F)
    (hd : 0 < D) : LocalTest F := by
  apply (decodes_iff_localTest hd F).mp
  intro L x y hx hy centerEq initial read
  exact decodeFixed hx hy hd centerEq initial
    (fun i late hi white => ⟨F,dual,read i late hi white⟩)

/-! ## Which records actually require self-duality? -/

/-- Test only records present at the last white reading of some window.
The terminal centre bit is unconstrained. -/
def WhiteDual {D : Nat} (F : AlignedReadout D) : Prop :=
  ∀ x, History (D+1) x → x (D-1) 0 = false →
    F (fun j => !historyAligned x D (D-1) j) = !F (historyAligned x D (D-1))

/-- Complement only the initial bit at −D and the eastern input at D−1.
All other nonpositive positions after time zero are built by the rule. -/
private def partner (D : Nat) (x : Nat → Int → Bool) : Nat → Int → Bool
  | 0, p => if p = -(D:Int) ∨ (p = 1 ∧ D = 1) then !x 0 p else x 0 p
  | t+1, p => if p ≤ 0 then
      rule (partner D x t (p-1)) (partner D x t p) (partner D x t (p+1))
    else if p = 1 ∧ t+2 = D then !x (t+1) p else x (t+1) p

private theorem partnerHistory (D : Nat) (x : Nat → Int → Bool) :
    History (D+1) (partner D x) := by
  intro t _ p hp
  rw [partner, ite_eq_left hp]

private theorem partnerEast (D : Nat) (x : Nat → Int → Bool) (t : Nat) :
    partner D x t 1 = if t+1=D then !x t 1 else x t 1 := by
  cases t with
  | zero => simp [partner,show (1:Int) ≠ -(D:Int) by omega,eq_comm]
  | succ t => simp [partner]

/-- The rightmost disagreement moves right exactly one step per date. -/
private theorem partnerFront {D : Nat} {x : Nat → Int → Bool} (hx : History (D+1) x)
    (t : Nat) (ht : t < D) (p : Int) (lo : (t:Int)-D ≤ p) (hi : p ≤ 0) :
    partner D x t p = if (t:Int)-D = p then !x t p else x t p := by
  induction t generalizing p with
  | zero => simp [partner,show p ≠ 1 by omega,eq_comm]
  | succ t ih =>
    have right : partner D x t (p+1) = x t (p+1) := by
      by_cases q : p+1 ≤ 0
      · rw [ih (by omega) _ (by omega) q, ite_eq_right (by omega)]
      rw [show p+1=1 by omega,partnerEast,ite_eq_right (by omega)]
    rw [partnerHistory D x t (by omega) p hi,hx t (by omega) p hi,right,
        ih (by omega) p (by omega) hi,ite_eq_right (by omega),
        ih (by omega) (p-1) (by omega) (by omega)]
    by_cases e : (t:Int)-D = p-1
    · rw [ite_eq_left e,ite_eq_left (by omega)]
      exact (by decide : ∀ a b c : Bool, rule (!a) b c = !rule a b c) _ _ _
    rw [ite_eq_right e,ite_eq_right (by omega)]

private theorem partnerRecord {D : Nat} (hd : 0 < D) {x : Nat → Int → Bool}
    (hx : History (D+1) x) :
    historyAligned (partner D x) D (D-1) = fun j => !historyAligned x D (D-1) j := by
  funext j
  unfold historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z,partnerEast,ite_eq_left (by omega)]
  rw [ite_eq_right z,ite_eq_right z,partnerFront hx _ (by omega) _ (by omega) (by omega),ite_eq_left (by omega)]

/-- Every realizable white record has a complementary partner with the
same centre window and the same preceding D−1 western neighbour readings. -/
theorem whitePartner {D : Nat} (hd : 0 < D) {x : Nat → Int → Bool}
    (hx : History (D+1) x) (white : x (D-1) 0 = false) :
    ∃ y, History (D+1) y ∧ (∀ i < D+1, x i 0 = y i 0) ∧
      (∀ i < D-1, x i (-1) = y i (-1)) ∧ x (D-1) (-1) ≠ y (D-1) (-1) ∧
      historyAligned y D (D-1) = fun j => !historyAligned x D (D-1) j := by
  have center : ∀ i < D, x i 0 = partner D x i 0 := by
    intro i hi
    rw [partnerFront hx i hi _ (by omega) (by omega),ite_eq_right (by omega)]
  have west : partner D x (D-1) (-1) = !x (D-1) (-1) := by
    rw [partnerFront hx _ (by omega) _ (by omega) (by omega),ite_eq_left (by omega)]
  refine ⟨partner D x,partnerHistory _ _,?_,?_,?_,partnerRecord hd hx⟩
  · intro i hi
    by_cases e : i < D
    · exact center i e
    rw [show i=D-1+1 by omega,hx _ (by omega) _ (by omega),
        partnerHistory D x _ (by omega) _ (by omega),← center _ (by omega),white]
    change rule (x (D-1) (-1)) false (x (D-1) 1) =
      rule (partner D x (D-1) (-1)) false (partner D x (D-1) 1)
    rw [west,partnerEast,ite_eq_left (by omega)]
    exact (by decide : ∀ a b : Bool, rule a false b = rule (!a) false (!b)) _ _
  · intro i hi
    rw [partnerFront hx i (by omega) _ (by omega) (by omega),ite_eq_right (by omega)]
  · rw [west]
    exact (by decide : ∀ a : Bool, a ≠ !a) _

/-- A fixed observer passes the local test exactly when it commutes
with complement on realizable white records alone. -/
theorem localTest_iff_whiteDual {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    LocalTest F ↔ WhiteDual F := by
  constructor
  · intro h x hx white
    obtain ⟨y,hy,c,w,diff,flip⟩ := whitePartner hd hx white
    apply (by decide : ∀ a b : Bool, (a = b → False) → b = !a)
    intro e
    exact diff (h x y hx hy c w white (by rwa [flip]))
  · intro h x y hx hy c w white eq
    have all : ∀ t d : Nat, t+d < D+1 → x t (-(d : Int)) = y t (-(d : Int)) := by
      apply decodeByStep hx hy c
      intro i hi prior _ east diff
      by_cases e : i < D-1
      · exact diff (w i e)
      have last : i=D-1 := by omega
      rw [last] at hi prior east diff
      have flip := historyReverse hx hy _ hi prior east diff D (by omega)
      rw [flip,h x hx white] at eq
      exact (by decide : ∀ b : Bool, b ≠ !b) _ eq
    exact all (D-1) 1 (by omega)

/-- Complete criterion for fixed observers of arbitrary left histories. -/
theorem decodes_iff_whiteDual {D : Nat} (hd : 0 < D) (F : AlignedReadout D) :
    Decodes F ↔ WhiteDual F :=
  (decodes_iff_localTest hd F).trans (localTest_iff_whiteDual hd F)

/-- The first and last pair agree internally, and the middle bit
differs from both pairs. These are precisely 00100 and 11011. -/
def barred (z : Fin 6 → Bool) : Bool :=
  (z 1 == z 2) && (z 2 != z 3) && (z 3 != z 4) && (z 4 == z 5)

/-- Even without imposing white at time 4, no western record has this shape.
Orchard Math Daily, Which Rule 30 observations give independent bits?,
reports this pair in an exhaustive moving-diagonal calculation for full rows.
Here we verify the exclusion with the left-half equations alone. -/
theorem barredFive {x : Nat → Int → Bool} (hx : History 6 x) :
    barred (historyAligned x 5 4) = false := by
  change ((x 4 (-1) == x 3 (-2)) && (x 3 (-2) != x 2 (-3)) &&
    (x 2 (-3) != x 1 (-4)) && (x 1 (-4) == x 0 (-5))) = false
  have r₀ := hx 0 (by decide) (-4) (by decide)
  have r₁ := hx 0 (by decide) (-3) (by decide)
  have r₂ := hx 0 (by decide) (-2) (by decide)
  have r₃ := hx 0 (by decide) (-1) (by decide)
  have r₄ := hx 1 (by decide) (-3) (by decide)
  have r₅ := hx 1 (by decide) (-2) (by decide)
  have r₆ := hx 1 (by decide) (-1) (by decide)
  have r₇ := hx 2 (by decide) (-2) (by decide)
  have r₈ := hx 2 (by decide) (-1) (by decide)
  have r₉ := hx 2 (by decide) 0 (by decide)
  have r₁₀ := hx 3 (by decide) (-1) (by decide)
  grind [rule]

/-- At depth five a decoder need not be self-dual on the entire cube. -/
theorem strictFive : ∃ F : AlignedReadout 5, Decodes F ∧ ¬SelfDual F := by
  let F : AlignedReadout 5 := fun z => z 0 || (barred z && z 3)
  refine ⟨F,(decodes_iff_whiteDual (by decide) F).mpr ?_,?_⟩
  · intro x hx white
    obtain ⟨y,hy,_,_,_,flip⟩ := whitePartner (by decide : 0 < 5) hx white
    have h := barredFive hy
    rw [flip] at h
    simp [F,barredFive hx,h]
  · intro h
    have e := h (fun j => j.val == 3)
    exact (by decide : true ≠ false) e

/-! ## A three-comparison blanking rule for full Rule 30 histories -/

-- Rows are read from east to west. Guess the two new eastern bits, then
-- determine all other parent bits by left permutivity.
private def inverseRow : List Bool → Bool → Bool → List Bool
  | [], b, c => [c,b]
  | a::r, b, c => c :: inverseRow r (rule a b c) b

private def westOr : List Bool → Bool
  | [a,b] => b || a
  | _::r => westOr r
  | [] => false

private def predecessors (rs : List (List Bool)) (test : Option Bool) :=
  (rs.flatMap (fun r => [inverseRow r false false, inverseRow r false true,
    inverseRow r true false, inverseRow r true true])).filter
    (fun a => match test with | none => true | some b => westOr a == b)

private def lastRows : List (List Bool) := [[false,false,false,false],[false,false,true,true]]

-- From one tick before the endpoint through seven ticks before it,
-- the numbers of surviving rows are 2, 4, 16, 3, 12, 48, 0.
set_option maxHeartbeats 2000000 in
private theorem emptyPredecessors :
    predecessors (predecessors (predecessors (predecessors (predecessors
      (predecessors lastRows (some true)) none) (some false)) none) none) (some false) = [] := by
  decide +kernel

private def eastWest (x : Nat → Int → Bool) (t : Nat) (j : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x t j :: eastWest x t (j-1) n

private theorem inverseEastWest {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (j : Int) (n : Nat) :
    inverseRow (eastWest x (t+1) j n) (x t j) (x t (j+1)) = eastWest x t (j+1) (n+2) := by
  induction n generalizing j with
  | zero => simp [eastWest, inverseRow]
  | succ n ih =>
    have e : ∀ a b c, rule (rule a b c) b c = a := by decide
    simp only [eastWest, inverseRow, step, e, Int.add_sub_cancel]
    simpa only [Int.sub_add_cancel, eastWest] using congrArg (List.cons (x t (j+1))) (ih (j-1))

private theorem survives {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (j : Int) (n : Nat) {rs : List (List Bool)} (test : Option Bool)
    (prev : eastWest x (t+1) j n ∈ rs)
    (ok : ∀ b, test = some b → westOr (eastWest x t (j+1) (n+2)) = b) :
    eastWest x t (j+1) (n+2) ∈ predecessors rs test := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨_, prev, ?_⟩
    rw [← inverseEastWest step]
    cases x t j <;> cases x t (j+1) <;> simp
  · cases test with
    | none => rfl
    | some b => simp [ok b rfl]

/-- If the centre is white and the three comparisons hold, the east bit
is already determined by the preceding centre. Full Rule 30, including
the east side, is essential here. -/
theorem threeTests {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    {v : Nat} (hv : 7 ≤ v) (white : x v 0 = false)
    (h2 : x (v-1) (-2) ≠ x (v-2) (-3))
    (h4 : x (v-3) (-4) = x (v-4) (-5))
    (h7 : x (v-6) (-7) = x (v-7) (-8)) :
    x v 1 ≠ x (v-1) 0 := by
  intro unchanged
  obtain ⟨t,rfl⟩ : ∃ t, v=t+7 := ⟨v-7,by omega⟩
  have start : ∀ a b c d : Bool, rule a b c = false → rule b c d = b →
      [d,c,b,a] ∈ lastRows := by decide
  have diff : ∀ a b c : Bool, rule a b c ≠ a → (b || c) = true := by decide
  have same : ∀ a b c : Bool, rule a b c = a → (b || c) = false := by decide
  have initial : eastWest x (t+6) 2 4 ∈ lastRows := by
    apply start (x (t+6) (-1)) (x (t+6) 0) (x (t+6) 1) (x (t+6) 2)
    · exact (step (t+6) 0).symm.trans white
    · exact (step (t+6) 1).symm.trans unchanged
  have b := survives step (t+5) 2 4 (some true) initial (by
    intro z hz
    cases hz
    exact diff (x (t+5) (-3)) (x (t+5) (-2)) (x (t+5) (-1))
      (fun e => h2 ((step (t+5) (-2)).trans e)))
  have c := survives step (t+4) 3 6 none b (by simp)
  have d := survives step (t+3) 4 8 (some false) c (by
    intro z hz
    cases hz
    exact same (x (t+3) (-5)) (x (t+3) (-4)) (x (t+3) (-3))
      ((step (t+3) (-4)).symm.trans h4))
  have e := survives step (t+2) 5 10 none d (by simp)
  have f := survives step (t+1) 6 12 none e (by simp)
  have g := survives step t 7 14 (some false) f (by
    intro z hz
    cases hz
    exact same (x t (-8)) (x t (-7)) (x t (-6)) ((step t (-7)).symm.trans h7))
  rw [emptyPredecessors] at g
  exact List.not_mem_nil g

/-- These two cells lie on or behind the last reconstructed diagonal. -/
def previousOr (x : Nat → Int → Bool) (i d : Nat) : Bool :=
  x (i-d) (-(d:Int)) || x (i-d) (1-(d:Int))

/-- A decoder can decide to omit a white reading using only earlier data. -/
def CanSkip (x : Nat → Int → Bool) (i : Nat) : Prop :=
  7 ≤ i ∧ previousOr x i 2 = true ∧ previousOr x i 4 = false ∧ previousOr x i 7 = false

/-- In a full history the preceding centre determines the eastern input here. -/
theorem skipEast {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    {v : Nat} (white : x v 0 = false) (skip : CanSkip x v) :
    x v 1 = !x (v-1) 0 := by
  obtain ⟨lo,a,b,c⟩ := skip
  apply (by decide : ∀ a b : Bool, a ≠ b → a = !b)
  apply threeTests step lo white
  · rw [show v-1=v-2+1 by omega,step]
    change (x (v-2) (-2) || x (v-2) (-1)) = true at a
    unfold rule
    rw [show (-2:Int)+1 = -1 by decide,a]
    exact (by decide : ∀ b : Bool, (b ^^ true) ≠ b) _
  · rw [show v-3=v-4+1 by omega,step]
    change (x (v-4) (-4) || x (v-4) (-3)) = false at b
    unfold rule
    rw [show (-4:Int)+1 = -3 by decide,b]
    exact (by decide : ∀ b : Bool, (b ^^ false) = b) _
  · rw [show v-6=v-7+1 by omega,step]
    change (x (v-7) (-7) || x (v-7) (-6)) = false at c
    unfold rule
    rw [show (-7:Int)+1 = -6 by decide,c]
    exact (by decide : ∀ b : Bool, (b ^^ false) = b) _

/-- In full Rule 30 histories, omit every reading at which CanSkip holds.
The decision uses only common, already recovered data. -/
theorem decodeSkipping {x y : Nat → Int → Bool} {L : Nat}
    (sx : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (sy : ∀ t j, y (t+1) j = rule (y t (j-1)) (y t j) (y t (j+1)))
    (centerEq : ∀ i < L, x i 0 = y i 0)
    (read : ∀ i, i+1 < L → x i 0 = false → ¬ CanSkip x i →
      ∃ D : Nat, 0 < D ∧ D ≤ i+1 ∧ ∃ F : AlignedReadout D, SelfDual F ∧
        F (historyAligned x D i) = F (historyAligned y D i)) :
    ∀ t d : Nat, t+d < L → x t (-(d : Int)) = y t (-(d : Int)) := by
  have hx : History L x := fun t _ j _ => sx t j
  have hy : History L y := fun t _ j _ => sy t j
  apply decodeByStep hx hy centerEq
  intro i hi prior white east diff
  by_cases skip : CanSkip x i
  · have lo := skip.1
    have old (d : Nat) (hd : 1 ≤ d) (le : d ≤ i) :
        previousOr x i d = previousOr y i d := by
      unfold previousOr
      rw [show 1-(d:Int) = -(↑(d-1 : Nat) : Int) by omega,
        prior (i-d) d (by omega), prior (i-d) (d-1) (by omega)]
    have other : CanSkip y i := by
      unfold CanSkip
      rw [← old 2 (by omega) (by omega),← old 4 (by omega) (by omega),← old 7 (by omega) (by omega)]
      exact skip
    apply east
    rw [skipEast sx white skip,skipEast sy ((centerEq i (by omega)).symm.trans white) other,
      centerEq (i-1) (by omega)]
  obtain ⟨D,_,bound,F,dual,eq⟩ := read i hi white skip
  rw [historyReverse hx hy i hi prior east diff D bound,dual] at eq
  exact (by decide : ∀ b : Bool, b ≠ !b) _ eq

/-! ## The single seed -/

/-- A black centre masks the report. -/
def alignedMask {D : Nat} (F : AlignedReadout D) (v : Nat) : Bool :=
  cell v 0 || F (aligned D v)

private theorem negRead (D v w : Nat) (east : cell v 1 ≠ cell w 1)
    (west : ∀ d : Nat, 0 < d → d ≤ D →
      cell (v-(d-1)) (-(d:Int)) ≠ cell (w-(d-1)) (-(d:Int))) :
    aligned D w = fun j => !aligned D v j := by
  funext j
  have neg : ∀ a b : Bool, a ≠ b → b = !a := by decide
  unfold aligned historyAligned
  by_cases z : j.val = 0
  · rw [ite_eq_left z,ite_eq_left z]
    exact neg _ _ east
  · rw [ite_eq_right z,ite_eq_right z]
    exact neg _ _ (west j.val (by omega) (by omega))

private theorem negMask {D v w : Nat} (white : cell v 0 = false)
    (same : cell v 0 = cell w 0) (flip : aligned D w = fun j => !aligned D v j)
    (F : AlignedReadout D) (dual : SelfDual F) :
    alignedMask F v ≠ alignedMask F w := by
  unfold alignedMask
  rw [← same,white,Bool.false_or,Bool.false_or,flip,dual]
  cases F (aligned D v) <;> decide

/-- A single date separates all self-dual functions simultaneously.
Both aligned vectors lie wholly within their respective recordings. -/
theorem alignedWitness (t u D : Nat) (lt : t < u)
    (centerEq : ∀ i ≤ u, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1)) :
    ∃ i < u, D ≤ i+1 ∧ cell (t+i) 0 = false ∧
      aligned D (u+i) = (fun j => !aligned D (t+i) j) ∧
      ∀ F : AlignedReadout D, SelfDual F → alignedMask F (t+i) ≠ alignedMask F (u+i) := by
  obtain ⟨i,hi,late,white,east,west⟩ := delayedWitness t u D lt centerEq initial
  have flip := negRead D (t+i) (u+i) east (fun d pos le => west d pos (by omega))
  exact ⟨i,hi,late,white,flip,negMask white (centerEq _ (by omega)) flip⟩

/-- The self-dual function may vary with the offset. At each white date
only one common function is needed, and only when every coordinate is
inside the window. No reading is required on the last date. -/
theorem alignedAge {t u L D : Nat} (ht : t < L) (hu : u < L)
    (centerEq : ∀ i < L, cell (t+i) 0 = cell (u+i) 0)
    (initial : ∀ i < D-1, cell (t+i) (-1) = cell (u+i) (-1))
    (agree : ∀ i, D ≤ i+1 → i+1 < L → cell (t+i) 0 = false →
      ∃ F : AlignedReadout D, SelfDual F ∧ alignedMask F (t+i) = alignedMask F (u+i)) :
    t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness t u D lt
      (fun i hi => centerEq i (by omega)) initial
    obtain ⟨F,dual,e⟩ := agree i late (by omega) white
    exact (sep F dual e).elim
  · exact eq
  · obtain ⟨i,hi,late,white,_,sep⟩ := alignedWitness u t D gt
      (fun i hi => (centerEq i (by omega)).symm) (fun i hi => (initial i hi).symm)
    obtain ⟨F,dual,e⟩ := agree i late (by omega) ((centerEq i (by omega)).trans white)
    exact (sep F dual e.symm).elim

/-- Each fixed self-dual function is aperiodic on the white mask under
an eventually periodic centre. This includes the single-coordinate case. -/
theorem alignedAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (alignedMask F) := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨v,k,late,_,_,_,white,east,west⟩ :=
    simultaneousLag hp per T (max D 1) (Nat.le_refl T) (by omega)
  have flip := negRead D v (v+k*P) east (fun d pos le => by
    rw [show v+k*P-(d-1)=v-(d-1)+k*P by omega]
    exact west d pos (by omega))
  have same := periodic_mul (f := fun t => cell t 0) per k v (by omega)
  exact negMask white same.symm flip F dual (periodic_mul mask k v (by omega)).symm

/-- Test the three changes directly on a western diagonal. For v ≥ 7 these
are the three previous OR values in CanSkip by the local rule. -/
def skipFlag (v : Nat) : Bool :=
  (cell (v-1) (-2) != cell (v-2) (-3)) &&
  (cell (v-3) (-4) == cell (v-4) (-5)) &&
  (cell (v-6) (-7) == cell (v-7) (-8))

/-- The decision on the incoming diagonal can be made before reading it. -/
theorem skipFlag_iff {v : Nat} (hv : 7 ≤ v) : skipFlag v = true ↔ CanSkip cell v := by
  unfold skipFlag CanSkip previousOr
  have e2 : (cell (v-1) (-2) != cell (v-2) (-3)) =
      (cell (v-2) (-2) || cell (v-2) (-1)) := by
    rw [show v-1=v-2+1 by omega,cell]
    exact (by decide : ∀ l c r : Bool, (rule l c r != l) = (c || r)) _ _ _
  have e4 : (cell (v-3) (-4) == cell (v-4) (-5)) =
      !(cell (v-4) (-4) || cell (v-4) (-3)) := by
    rw [show v-3=v-4+1 by omega,cell]
    exact (by decide : ∀ l c r : Bool, (rule l c r == l) = !(c || r)) _ _ _
  have e7 : (cell (v-6) (-7) == cell (v-7) (-8)) =
      !(cell (v-7) (-7) || cell (v-7) (-6)) := by
    rw [show v-6=v-7+1 by omega,cell]
    exact (by decide : ∀ l c r : Bool, (rule l c r == l) = !(c || r)) _ _ _
  rw [e2,e4,e7]
  simp [hv,and_assoc]

private theorem omitForces {v : Nat} (hv : 7 ≤ v) (white : cell v 0 = false)
    (yes : skipFlag v = true) : cell v 1 ≠ cell (v-1) 0 := by
  simp [skipFlag] at yes
  exact threeTests (fun _ _ => rfl) hv white yes.1.1 yes.1.2 yes.2

/-- Reporting a constant on the omitted white dates still suffices.
Initial dates before the three comparisons exist are left unmasked by skipFlag. -/
def reducedMask {D : Nat} (F : AlignedReadout D) (v : Nat) : Bool :=
  (decide (7 ≤ v) && skipFlag v) || alignedMask F v

/-- Given a periodic centre, no fixed self-dual report is eventually
periodic even after blanking the dates certified by threeTests. -/
theorem reducedAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (reducedMask F) := by
  intro obs
  obtain ⟨T,P,hp,per,mask⟩ := common_period ep obs
  obtain ⟨v,k,late,_,_,_,white,east,west⟩ :=
    simultaneousLag hp per T (max D 8) (by omega) (by omega)
  have bit (d : Nat) (hd : 0 < d) (le : d ≤ max D 8) :
      cell (v+k*P-(d-1)) (-(d:Int)) = !cell (v-(d-1)) (-(d:Int)) := by
    rw [show v+k*P-(d-1)=v-(d-1)+k*P by omega]
    exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ (west d hd le)
  have eq : skipFlag (v+k*P) = skipFlag v := by
    have f (a b : Bool) : ((!a) == (!b)) = (a == b) := by cases a <;> cases b <;> rfl
    have g (a b : Bool) : ((!a) != (!b)) = (a != b) := by cases a <;> cases b <;> rfl
    unfold skipFlag
    have t2 := bit 2 (by decide) (by omega)
    have t3 := bit 3 (by decide) (by omega)
    have t4 := bit 4 (by decide) (by omega)
    have t5 := bit 5 (by decide) (by omega)
    have t7 := bit 7 (by decide) (by omega)
    have t8 := bit 8 (by decide) (by omega)
    change cell (v+k*P-1) (-2) = !cell (v-1) (-2) at t2
    change cell (v+k*P-2) (-3) = !cell (v-2) (-3) at t3
    change cell (v+k*P-3) (-4) = !cell (v-3) (-4) at t4
    change cell (v+k*P-4) (-5) = !cell (v-4) (-5) at t5
    change cell (v+k*P-6) (-7) = !cell (v-6) (-7) at t7
    change cell (v+k*P-7) (-8) = !cell (v-7) (-8) at t8
    rw [t2,t3,t4,t5,t7,t8,f,f,g]
  have same := periodic_mul (f := fun t => cell t 0) per k v (by omega)
  have no : skipFlag v = false := by
    cases o : skipFlag v with
    | false => rfl
    | true =>
      have a := omitForces (by omega) white o
      have b := omitForces (by omega) (same.trans white) (eq.trans o)
      rw [show v+k*P-1=v-1+k*P by omega,periodic_mul (f := fun t => cell t 0) per k (v-1) (by omega)] at b
      exact False.elim (east ((by decide : ∀ a b c : Bool, a≠c → b≠c → a=b) _ _ _ a b))
  have flip := negRead D v (v+k*P) east (fun d pos le => by
    rw [show v+k*P-(d-1)=v-(d-1)+k*P by omega]
    exact west d pos (by omega))
  have e := periodic_mul mask k v (by omega)
  simp only [reducedMask,eq,no,Bool.and_false,Bool.false_or] at e
  exact negMask white same.symm flip F dual e.symm

/-! ## Choosing a lag from a fixed set of differences -/

def Match (x y w : Nat) := ∀ j < w, cell (x+j) (-1) = cell (y+j) (-1)

/-- At most K histories of length w on each relevant phase of the clock.
Restricting the base date to T modulo d gives all phases for d=1 and just
one chosen phase for d=p. -/
def Cap (T p w K : Nat) (d : Nat := 1) := ∀ S ≥ T, d ∣ S-T → ∀ a : Nat → Nat, ∃ i j,
  i < j ∧ j ≤ K ∧ Match (S+a i*p) (S+a j*p) w

/-- This bound ignores all restrictions on the western neighbour. -/
theorem binaryCap (T p w : Nat) : Cap T p w (2^w) := by
  intro S _ _ a
  let f := fun i => (List.range w).map (fun j => cell (S+a i*p+j) (-1))
  obtain ⟨i,j,l,u,e⟩ := pigeonhole w f (by intro i; simp [f])
  refine ⟨i,j,l,u,fun k hk => ?_⟩
  exact List.map_inj_left.mp e k (List.mem_range.mpr hk)

private theorem first (x y n : Nat) (e : ¬ Match x y n) :
    ∃ i < n, Match x y i ∧ cell (x+i) (-1) ≠ cell (y+i) (-1) := by
  induction n with
  | zero => exact (e (fun _ h => (Nat.not_lt_zero _ h).elim)).elim
  | succ n ih =>
    by_cases t : Match x y n
    · refine ⟨n,by omega,t,fun d => e (fun j hj => ?_)⟩
      by_cases g : j=n
      · rwa [g]
      exact t j (by omega)
    obtain ⟨i,hi,h,w⟩ := ih t
    exact ⟨i,by omega,h,w⟩

private theorem centers {T p S : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hs : T ≤ S) (m n i : Nat) : cell (S+m*p+i) 0 = cell (S+n*p+i) 0 := by
  have f (k : Nat) : cell (S+k*p+i) 0 = cell (S+i) 0 := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f := fun t => cell t 0) per k _ (by omega)
  exact (f m).trans (f n).symm

/-- Only white dates need to be counted. On a black date the next centre
bit already determines the western bit. -/
theorem maskedCap {T p w W d : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (count : ∀ S ≥ T, d ∣ S-T → (delayedPrefix S (w+1)).length ≤ W) :
    Cap T p w (2^W) d := by
  intro S hs mul a
  let f (k : Nat) := (delayedPrefix S (w+1)).map (fun i => cell (S+a k*p+i) (-1))
  obtain ⟨m,n,lt,le,e⟩ := pigeonhole (delayedPrefix S (w+1)).length f
    (by intro k; simp [f])
  refine ⟨m,n,lt,Nat.le_trans le (Nat.pow_le_pow_right (by omega) (count S hs mul)),?_⟩
  intro i hi
  have fixed (k : Nat) : cell (S+a k*p+i) 0 = cell (S+i) 0 := by
    simpa using centers per hs (a k) 0 i
  cases c : cell (S+i) 0 with
  | false =>
    exact List.map_inj_left.mp e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [c]⟩)
  | true =>
    change cell (S+a m*p+i) (0-1) = cell (S+a n*p+i) (0-1)
    rw [cell_left _ 0,cell_left _ 0,(fixed m).trans c,(fixed n).trans c,Bool.true_or,Bool.true_or,
      Nat.add_assoc (S+a m*p),Nat.add_assoc (S+a n*p),centers per hs _ (a n) (i+1)]

/-- For one selected starting phase it suffices to count the white dates
of a single window. -/
theorem onePhaseCap {T p w : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    Cap T p w (2^(delayedPrefix T (w+1)).length) p := by
  apply maskedCap per
  intro S hs mul
  have e (i : Nat) : cell (S+i) 0 = cell (T+i) 0 := by
    obtain ⟨k,hk⟩ := mul
    rw [Nat.mul_comm] at hk
    simpa [show T+k*p=S by omega] using centers per (S:=T) (by omega) k 0 i
  simp [delayedPrefix,e]

/-- A common shift by a multiple of d places the first differing bit in
the d positions starting at q. -/
private theorem fork {T p S d : Nat} (hp : 0 < p) (hd : 0 < d)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (q : Nat) :
    ∃ b ≥ S, d ∣ b-S ∧ ∃ m n i, m < n ∧ q ≤ i ∧ i < q+d ∧ b+n*p+i < 2*(S+2^q*p) ∧
      Match (b+m*p) (b+n*p) i ∧ cell (b+m*p+i) (-1) ≠ cell (b+n*p+i) (-1) := by
  obtain ⟨m,n,lt,le,e⟩ := binaryCap T p q S hs (Nat.one_dvd _) id
  change Match (S+m*p) (S+n*p) q at e
  have diff : ¬ Match (S+m*p) (S+n*p) (S+n*p) := by
    intro h
    have g := Nat.mul_lt_mul_of_pos_right lt hp
    obtain ⟨i,hi,lo,_⟩ := delayedWitness (S+m*p) (S+n*p) (S+n*p+1)
      (by omega) (fun j _ => centers per hs _ _ j) h
    omega
  obtain ⟨i,hi,h,j⟩ := first _ _ _ diff
  have big : q ≤ i := Nat.le_of_not_gt (fun t => j (e _ t))
  let z := d*((i-q)/d)
  have eq : (i-q)%d + z = i-q := Nat.mod_add_div _ _
  have lim := Nat.mod_lt (i-q) hd
  let b := S+z
  have bound := Nat.mul_le_mul_right p le
  refine ⟨b,by unfold b; omega,⟨(i-q)/d,by unfold b z; omega⟩,
    m,n,i-z,lt,by omega,by omega,by unfold b; omega,?_,?_⟩
  · intro k hk
    rw [show b+m*p+k=S+m*p+(z+k) by unfold b; omega,
      show b+n*p+k=S+n*p+(z+k) by unfold b; omega]
    exact h _ (by omega)
  · rwa [show b+m*p+(i-z)=S+m*p+i by unfold b; omega,
      show b+n*p+(i-z)=S+n*p+i by unfold b; omega]

/-- A collision among K chosen translates. The common shift may be a
multiple of d when d is at most both the period and the width. -/
theorem collision {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ C ≥ S, ∃ i j, i < j ∧ j ≤ L ∧
      C+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) ∧
      Match (C+a i*p) (C+a j*p) w := by
  let q := a L*p+(w-d)
  obtain ⟨b,hb,dv,m,n,v,mn,vlo,vhi,lim,same,last⟩ := fork hp hd per hs q
  have agree (i : Nat) (hi : i < L) :
      Match (b+m*p+a i*p) (b+n*p+a i*p) w := by
    have l := Nat.mul_le_mul_right p (inc i L hi (by omega))
    rw [Nat.succ_mul] at l
    intro s hs'
    rw [Nat.add_assoc,Nat.add_assoc (b+n*p)]
    exact same _ (by unfold q at vlo; omega)
  have bound (z j : Nat) (hz : z ≤ n) (hj : j ≤ L) :
      b+z*p+a j*p+(w-d) < 2*(S+2^(a L*p+(w-d))*p) := by
    have l : a j ≤ a L := by
      rcases Nat.lt_or_eq_of_le hj with u|u
      · exact Nat.le_of_lt (inc j L u (by omega))
      exact Nat.le_of_eq (congrArg a u)
    have := Nat.mul_le_mul_right p l
    have := Nat.mul_le_mul_right p hz
    unfold q at lim vlo
    omega
  let f (i : Nat) := if i ≤ L then m+a i else n+a L
  have dv2 : d ∣ b-T := by
    rw [show b-T=b-S+(S-T) by omega]
    exact Nat.dvd_add dv mult
  obtain ⟨i,j,lt,le,e⟩ := cap b (by omega) dv2 f
  unfold f at e
  rw [ite_eq_left (show i ≤ L by omega),Nat.add_mul,← Nat.add_assoc] at e
  by_cases small : j ≤ L
  · rw [ite_eq_left small,Nat.add_mul,← Nat.add_assoc] at e
    exact ⟨b+m*p,by omega,i,j,lt,small,bound m j (by omega) small,e⟩
  rw [ite_eq_right small,Nat.add_mul,← Nat.add_assoc] at e
  by_cases eq : i = L
  · subst i
    apply False.elim
    apply last
    unfold q at vlo vhi
    rw [show v=a L*p+(v-a L*p) by omega,← Nat.add_assoc,← Nat.add_assoc]
    exact e (v-a L*p) (by omega)
  refine ⟨b+n*p,by omega,i,L,by omega,by omega,bound n L (by omega) (by omega),?_⟩
  intro k hk
  exact (agree i (by omega) k hk).symm.trans (e k hk)

/-- All observations lie after S and before a finite explicit deadline. -/
theorem selected {T p S w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hs : T ≤ S) (mult : d ∣ S-T)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ ∃ t ≥ S+w, t+(a j-a i)*p < 4*(S+2^(a L*p+(w-d))*p) ∧
      cell t 0 = false ∧ aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u) := by
  obtain ⟨C,hc,i,j,lt,le,lim,e⟩ := collision hp per hs mult hd dp hw cap a inc
  have pair := inc i j lt le
  have gap := Nat.mul_lt_mul_of_pos_right pair hp
  obtain ⟨k,b,d,z,flip,_⟩ := alignedWitness (C+a i*p) (C+a j*p) (w+1)
    (by omega) (fun s _ => centers per (S:=C) (by omega) _ _ s) e
  have eq : C+a i*p+k+(a j-a i)*p = C+a j*p+k := by
    have v : a i*p+(a j-a i)*p = a j*p := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt pair)]
    omega
  refine ⟨i,j,lt,le,C+a i*p+k,by omega,by omega,z,?_⟩
  rwa [eq]

/-- A finite union of bounded sets is bounded. -/
private theorem uniform {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ i ≤ k, ∃ N, ∀ t ≥ N, ¬ P i t) :
    ∃ N, ∀ i ≤ k, ∀ t ≥ N, ¬ P i t := by
  induction k with
  | zero =>
    obtain ⟨N,q⟩ := h 0 (by omega)
    exact ⟨N,fun i hi => by rwa [show i=0 by omega]⟩
  | succ k ih =>
    obtain ⟨M,m⟩ := ih (fun i hi => h _ (by omega))
    obtain ⟨N,n⟩ := h (k+1) (by omega)
    refine ⟨M+N,fun i hi t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact m i (by omega) _ (by omega)
    exact n _ (by omega)

def Good (D lag : Nat) := ∀ S : Nat, ∃ t ≥ S, cell t 0 = false ∧
    aligned D (t+lag) = (fun u => !aligned D t u)

/-- The selected pair is fixed once and works past every cutoff. -/
theorem everyDifferenceSet {T p w L d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (cap : Cap T p w (L+1) d)
    (a : Nat → Nat) (inc : ∀ i j, i < j → j ≤ L → a i < a j) :
    ∃ i j, i < j ∧ j ≤ L ∧ Good (w+1) ((a j-a i)*p) := by
  apply Classical.byContradiction
  intro no
  let X (i j t : Nat) := i < j ∧ cell t 0 = false ∧
    aligned (w+1) (t+(a j-a i)*p) = (fun u => !aligned (w+1) t u)
  have cut (i j : Nat) (le : j ≤ L) : ∃ N, ∀ t ≥ N, ¬ X i j t := by
    apply Classical.byContradiction
    intro bad
    have often (S : Nat) : ∃ t ≥ S, X i j t := by
      apply Classical.byContradiction
      intro none
      exact bad ⟨S,fun t ht z => none ⟨t,ht,z⟩⟩
    obtain ⟨_,_,lt,_⟩ := often 0
    apply no
    refine ⟨i,j,lt,le,fun S => ?_⟩
    obtain ⟨t,ht,_,z⟩ := often S
    exact ⟨t,ht,z⟩
  have cut' (i : Nat) : ∃ N, ∀ t ≥ N, ¬ ∃ j ≤ L, X i j t := by
    obtain ⟨N,q⟩ := uniform (P:=X i) L (cut i)
    exact ⟨N,fun t ht ⟨j,le,z⟩ => q _ le t ht z⟩
  obtain ⟨N,q⟩ := uniform (P:=fun i t => ∃ j ≤ L, X i j t) L (fun i _ => cut' i)
  have high : N ≤ d*N := by simpa using Nat.mul_le_mul_right N hd
  have dv : d ∣ T+d*N-T := ⟨N, by omega⟩
  obtain ⟨i,j,lt,le,t,ht,_,z⟩ := selected hp per (S:=T+d*N) (by omega) dv hd dp hw cap a inc
  exact q i (by omega) t (by omega) ⟨j,le,lt,z⟩

/-- In particular, the multiplier is strictly below the alphabet size. -/
theorem shorter {T p w K d : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hd : 0 < d) (dp : d ≤ p) (hw : d ≤ w) (hK : 0 < K) (cap : Cap T p w K d) :
    ∃ h, 0 < h ∧ h < K ∧ Good (w+1) (h*p) := by
  obtain ⟨L,rfl⟩ : ∃ L, K=L+1 := ⟨K-1,by omega⟩
  obtain ⟨i,j,lt,le,g⟩ := everyDifferenceSet hp per hd dp hw cap id (fun i j l _ => l)
  exact ⟨j-i,by omega,by omega,g⟩

/-- If w covers at least one period, count white dates at any one chosen
phase. This includes a phase minimising the white count. -/
theorem shorterMasked {T p w : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) (hw : p ≤ w) :
    ∃ h, 0 < h ∧ h < 2^(delayedPrefix T (w+1)).length ∧ Good (w+1) (h*p) :=
  shorter hp per hp (Nat.le_refl _) hw (Nat.pow_pos (by omega)) (onePhaseCap per)

/-! ## A prescribed lag when only one phase can vary -/

/-- The centre depends only on the clock phase. -/
def Clock (T p : Nat) : Prop :=
  ∀ t u, T ≤ t → T ≤ u → (t-T)%p = (u-T)%p → cell t 0 = cell u 0

/-- At each phase other than r, column −1 is fixed after H. -/
def OneFree (T H p r : Nat) : Prop :=
  ∀ t u, H ≤ t → H ≤ u → (t-T)%p = (u-T)%p → (t-T)%p ≠ r →
    cell t (-1) = cell u (-1)

private theorem samePhase {T p t h : Nat} (ht : T ≤ t) (mult : p ∣ h) :
    (t-T)%p = (t+h-T)%p := by
  obtain ⟨k,rfl⟩ := mult
  rw [show t+p*k-T=t-T+p*k by omega,Nat.add_mul_mod_self_left]

private theorem phaseGap {a b p : Nat} (lt : a < b) (eq : a%p = b%p) : a+p ≤ b := by
  have ea := Nat.mod_add_div a p
  have eb := Nat.mod_add_div b p
  have div : a/p < b/p := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left p h
    omega
  have z := Nat.mul_le_mul_left p div
  rw [Nat.mul_succ] at z
  omega

private theorem alone {a b T p r : Nat} (ha : T ≤ a) (hb : T ≤ b)
    (lo : a < b+p) (hi : b < a+p) (e : (a-T)%p = r) (f : (b-T)%p = r) : a=b := by
  rcases Nat.lt_trichotomy a b with g|g|g
  · have := phaseGap (show a-T < b-T by omega) (e.trans f.symm)
    omega
  · exact g
  · have := phaseGap (show b-T < a-T by omega) (f.trans e.symm)
    omega

/-- The plus-one reading and all shifted western readings through depth 2p
reverse at lag h. At that endpoint the centre is white and the clock is on
its sole unfrozen phase. All the observations lie at dates at least S. -/
def Reversal (T p r S h : Nat) : Prop :=
  ∃ t, S+(2*p-1) ≤ t ∧ t < 4*S+2*p+7*h ∧ (t-T)%p = r ∧
    cell t 0 = false ∧ aligned (2*p) (t+h) = (fun j => !aligned (2*p) t j) ∧
    ∀ F : AlignedReadout (2*p), SelfDual F → alignedMask F t ≠ alignedMask F (t+h)

/-- At the prescribed lag h, some matched bit occurs at the exceptional phase.
Otherwise a comparison at twice the lag could not separate the two dates. -/
private theorem matched {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S) (pos : 0 < h) (mult : p ∣ h) :
    ∃ v, S+p-1 ≤ v ∧ v < 2*(S+p-1)+3*h ∧ (v-T)%p = r ∧
      cell v (-1) = cell (v+h) (-1) := by
  let a := S+p-1
  have mm : p ∣ h+h := Nat.dvd_add mult mult
  obtain ⟨i,hi,_,_,_,eq⟩ := delayedWitness a (a+(h+h)) 1 (by omega) (fun j _ => by
    rw [show a+(h+h)+j = a+j+(h+h) by omega]
    have ht : T ≤ a+j := by unfold a; omega
    exact clock _ _ ht (by omega) (samePhase ht mm)) (by intro j hj; omega)
  have e := eq 1 (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.sub_zero,Int.ofNat_one] at e
  rw [show a+(h+h)+i = a+i+(h+h) by omega] at e
  have late : H ≤ a+i := by unfold a; omega
  have active : (a+i-T)%p = r := by
    apply Classical.byContradiction
    intro bad
    exact e (free _ _ late (by omega) (samePhase (by omega) mm) bad)
  by_cases good : cell (a+i) (-1) = cell (a+i+h) (-1)
  · exact ⟨a+i, by unfold a; omega, by change a+i < 2*a+3*h; omega, active, good⟩
  refine ⟨a+i+h,by unfold a; omega,by change a+i+h < 2*a+3*h; omega,
    (samePhase (T:=T) (t:=a+i) (by omega) mult).symm.trans active,?_⟩
  rw [Nat.add_assoc (a+i) h h]
  exact (by decide : ∀ x y z : Bool, x ≠ z → x ≠ y → y=z) _ _ _ e good

/-- Stronger than choosing a short multiple by counting initial histories.
The lag can be fixed before any colours are seen. -/
theorem prescribed {T H p r S h : Nat} (hp : 0 < p) (clock : Clock T p)
    (free : OneFree T H p r) (hT : T ≤ H) (hS : H ≤ S)
    (pos : 0 < h) (mult : p ∣ h) : Reversal T p r S h := by
  obtain ⟨v,lo,hi,active,e⟩ := matched hp clock free hT hS pos mult
  let a := v-(p-1)
  have late : S ≤ a := by unfold a; omega
  have initial (j : Nat) (hj : j < 2*p-1) : cell (a+j) (-1) = cell (a+h+j) (-1) := by
    rw [show a+h+j = a+j+h by omega]
    by_cases rj : (a+j-T)%p = r
    · have av := alone (show T ≤ a+j by omega) (show T ≤ v by omega)
        (by unfold a; omega) (by unfold a; omega) rj active
      rwa [av]
    exact free _ _ (by omega) (by omega) (samePhase (by omega) mult) rj
  obtain ⟨i,hi',d,w,f,g⟩ := alignedWitness a (a+h) (2*p) (by omega) (fun j _ => by
    rw [show a+h+j = a+j+h by omega]
    exact clock _ _ (by omega) (by omega) (samePhase (by omega) mult)) initial
  rw [show a+h+i = a+i+h by omega] at f g
  refine ⟨a+i,by omega,by unfold a at *; omega,?_,w,f,g⟩
  apply Classical.byContradiction
  intro other
  have q := free (a+i) (a+i+h) (by omega) (by omega) (samePhase (by omega) mult) other
  have opposite := congrFun f (⟨1,by omega⟩ : Fin (2*p+1))
  change cell (a+i+h) (-1) = !cell (a+i) (-1) at opposite
  rw [← q] at opposite
  exact (by decide : ∀ b : Bool, b ≠ !b) _ opposite

end Ruliology.CellularAutomata.Rule30DiagonalReversal

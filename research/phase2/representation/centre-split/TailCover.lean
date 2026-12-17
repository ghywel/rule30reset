import Recurrent
import Ruliology.CellularAutomata.Rule30Jen

/-!
# Finite covers and a common period away from the boundary

Kopra’s Theorem 4.7 (published version, compare Rule30Equivalents.LimitPoints) uses finitely
many limit points to find eventually periodic windows, then apply Jen.
Here we work directly with a finite list covering all late prefixes,
on either side of a boundary. One period, at most the size of the list,
works for every sufficiently deep column. The onset may depend on the
column. This also gives the converse. For the seed, the qualitative
non-cover conclusion also follows from Kurtuluş's Rule30LateForks.
-/
namespace SplitForecast.Recurrent
open Ruliology.CellularAutomata Rule30Jen

/-- A fixed local update at each interior site. The update may vary with
the site. Site zero is unrestricted. -/
def Interior (W : Nat → Word) : Prop :=
  ∀ s t j : Nat, 0 < j →
    W s (j-1) = W t (j-1) → W s j = W t j → W s (j+1) = W t (j+1) →
    W (s+1) j = W (t+1) j

/-- Pick a cut after all last differences of pairs with equal tails. -/
private theorem tail_cut (S : List Word) :
    ∃ d, ∀ X ∈ S, ∀ Y ∈ S, (∀ j, d < j → X j = Y j) → X d = Y d := by
  have pair (p : Word × Word) :
      ∃ d, ∀ i ≥ d, (∀ j, i < j → p.1 j = p.2 j) → p.1 i = p.2 i := by
    by_cases h : ∃ d, ∀ i ≥ d, p.1 i = p.2 i
    · obtain ⟨d,u⟩ := h
      exact ⟨d,fun i hi _ => u i hi⟩
    exact ⟨0,fun i _ u => False.elim (h ⟨i+1,fun j hj => u j (by omega)⟩)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice pair
  obtain ⟨d,hd⟩ := finite_bound (S.flatMap fun X => S.map (fun Y => (X,Y))) f
  refine ⟨d,fun X hx Y hy => hf (X,Y) d (hd _ ?_)⟩
  exact List.mem_flatMap.mpr ⟨X,hx,List.mem_map.mpr ⟨Y,hy,rfl⟩⟩

variable {W : Nat → Word}

/-- On any sufficiently late row, a fixed finite interior window selects
the whole tail of its covering word. Equality of these windows propagates
one tick. A repeated window gives the same period at every deep site. -/
theorem common_tail_period (locality : Interior W) (S : List Word)
    (cover : ∀ n, ∃ T, ∀ t ≥ T, ∃ Y ∈ S, Prefix (W t) Y n) :
    ∃ d p : Nat, 0 < p ∧ p ≤ S.length ∧
      ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j := by
  obtain ⟨d,cut⟩ := tail_cut S
  let tail := fun X : Word => fun i : Nat => X (d+1+i)
  obtain ⟨n,sep⟩ := separate (S.map tail)
  let win := fun X : Word => (List.range (n+1)).map (tail X)
  have eqWin {X Y : Word} (h : win X = win Y) :
      ∀ j, d < j → j ≤ d+n+1 → X j = Y j := by
    intro j l u
    have e := List.map_inj_left.mp h (j-(d+1)) (List.mem_range.mpr (by omega))
    simpa only [tail,show d+1+(j-(d+1))=j by omega] using e
  have readWin {X Y : Word} (h : ∀ j, d < j → j ≤ d+n+1 → X j = Y j) : win X = win Y := by
    apply List.map_inj_left.mpr
    intro i hi
    have := List.mem_range.mp hi
    exact h _ (by omega) (by omega)
  have lift (m : Nat) (hm : d+n+1 < m) {s t : Nat}
      (hs : ∃ X ∈ S, Prefix (W s) X m) (ht : ∃ Y ∈ S, Prefix (W t) Y m)
      (e : win (W s) = win (W t)) : ∀ j, d ≤ j → j < m → W s j = W t j := by
    obtain ⟨X,hX,px⟩ := hs
    obtain ⟨Y,hY,py⟩ := ht
    have same : tail X = tail Y := by
      apply sep _ (List.mem_map_of_mem hX) _ (List.mem_map_of_mem hY)
      intro i hi
      exact (px (d+1+i) (by omega)).symm.trans
        ((eqWin e _ (by omega) (by omega)).trans (py _ (by omega)))
    have more (j : Nat) (hj : d < j) : X j = Y j := by
      have z := congrFun same (j-(d+1))
      simpa only [tail,show d+1+(j-(d+1))=j by omega] using z
    intro j l u
    rw [px j u,py j u]
    by_cases h : d < j
    · exact more j h
    rw [show j=d by omega]
    exact cut X hX Y hY more
  obtain ⟨T,cov⟩ := cover (d+n+3)
  let b := fun k => win (W (T+k))
  have repeatWin : ∃ s t, s < t ∧ t ≤ S.length ∧ b s = b t := by
    apply Classical.byContradiction
    intro bad
    have nd := nodup_map_of_inj b (show (List.range (S.length+1)).Nodup from List.nodup_range) (by
      intro i hi j hj eq
      have := List.mem_range.mp hi
      have := List.mem_range.mp hj
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact False.elim (bad ⟨i,j,h,by omega,eq⟩)
      · exact h
      exact False.elim (bad ⟨j,i,h,by omega,eq.symm⟩))
    have sz := length_le_of_subset (l₂:=S.map win) nd (by
      intro w hw
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨X,hX,px⟩ := cov (T+k) (by omega)
      exact List.mem_map.mpr ⟨X,hX,(readWin (fun j _ u => px j (by omega))).symm⟩)
    simp only [List.length_map,List.length_range] at sz
    omega
  obtain ⟨s,t,lt,bound,eq⟩ := repeatWin
  have rep (k : Nat) : win (W (T+s+k)) = win (W (T+t+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have r := lift _ (by omega) (cov _ (by omega)) (cov _ (by omega)) ih
      apply readWin
      intro j l u
      exact locality _ _ j (by omega) (r _ (by omega) (by omega)) (r _ (by omega) (by omega))
        (r _ (by omega) (by omega))
  refine ⟨d,t-s,by omega,by omega,fun j hj => ?_⟩
  obtain ⟨U,hU⟩ := cover (d+n+3+j)
  refine ⟨max U (T+s),fun a ha => ?_⟩
  have h := rep (a-(T+s))
  rw [show T+t+(a-(T+s)) = a+(t-s) by omega,show T+s+(a-(T+s)) = a by omega] at h
  exact lift _ (by omega) (hU _ (by omega)) (hU _ (by omega)) h.symm j hj (by omega)

/-- Conversely, put the periodic parts together according to time modulo p.
Allow every possible prefix of length d. No local rule is needed. -/
theorem small_of_tail_period {d p : Nat} (hp : 0 < p)
    (per : ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j) :
    Small W (fun _ => True) := by
  have allSites (j : Nat) : ∃ A, ∀ t ≥ A, d ≤ j → W (t+p) j = W t j := by
    by_cases h : d ≤ j
    · obtain ⟨A,b⟩ := per j h
      exact ⟨A,fun t ht _ => b t ht⟩
    exact ⟨0,fun _ _ l => False.elim (h l)⟩
  obtain ⟨A,a⟩ := Classical.axiomOfChoice allSites
  have reps (j : Nat) (hj : d ≤ j) (t : Nat) (ht : A j ≤ t) (k : Nat) :
      W (t+p*k) j = W t j := by
    induction k with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,a j _ (by omega) hj,ih]
  let pick := fun i (u : List Bool) (j : Nat) =>
    if j < d then u.getD j false else W (i+p*A j) j
  refine ⟨(List.range p).flatMap (fun i => (allLists d).map (pick i)),fun n => ?_⟩
  obtain ⟨T,hT⟩ := finite_bound (List.range n) A
  refine ⟨T,?_⟩
  intro t ht _
  let u := (List.range d).map (W t)
  have hu : u ∈ allLists d := by simpa [u] using mem_allLists u
  refine ⟨pick (t%p) u,List.mem_flatMap.mpr ⟨t%p,List.mem_range.mpr (Nat.mod_lt _ hp),
    List.mem_map.mpr ⟨u,hu,rfl⟩⟩,fun j hj => ?_⟩
  by_cases e : j < d
  · simp [pick,e,u,List.getD_eq_getElem?_getD]
  have b : A j ≤ p*A j := Nat.le_mul_of_pos_left _ hp
  have h := Nat.mod_add_div t p
  simp only [pick,ite_eq_right e]
  rw [← reps j (by omega) t (Nat.le_trans (hT j (List.mem_range.mpr hj)) ht) (A j),
      ← reps j (by omega) (t%p+p*A j) (by omega) (t/p)]
  congr 1
  omega

/-- The same period eventually works at every depth beyond some cut, with
possibly different starting times, exactly when there is a finite cover. -/
theorem small_iff_tail_period (locality : Interior W) :
    Small W (fun _ => True) ↔
      ∃ d p : Nat, 0 < p ∧ ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨d,p,hp,_,v⟩ := common_tail_period locality S (fun n => by simpa using h n)
    exact ⟨d,p,hp,v⟩
  rintro ⟨_,_,hp,v⟩
  exact small_of_tail_period hp v

/-- Any interior evolution that forbids two adjacent periodic columns
has no finite late prefix cover. -/
theorem no_cover_of_adjacent (locality : Interior W)
    (adj : ∀ j, EventuallyPeriodic (fun t => W t (j+1)) →
      EventuallyPeriodic (fun t => W t j) → False) :
    ¬ Small W (fun _ => True) := by
  intro h
  obtain ⟨d,p,hp,v⟩ := (small_iff_tail_period locality).mp h
  have periodic (j : Nat) (hj : d ≤ j) : EventuallyPeriodic (fun t => W t j) := by
    obtain ⟨A,f⟩ := v j hj
    exact ⟨A,p,hp,f⟩
  exact adj d (periodic _ (by omega)) (periodic _ (by omega))

/-- The singleton's strict west, numbered outwards from site −1. -/
theorem seed_no_cover : ¬ Small (fun t j => cell t (-(j:Int)-1)) (fun _ => True) := by
  apply no_cover_of_adjacent
  · intro s t j hj a b c
    dsimp only at a b c ⊢
    rw [cell,cell,show -(j:Int)-1-1 = -↑(j+1)-1 by omega,
        show -(j:Int)-1+1 = -↑(j-1)-1 by omega,a,b,c]
  intro j n m
  apply not_adjacent _ n
  rw [show -(↑(j+1):Int)-1+1 = -↑j-1 by omega]
  exact m

end SplitForecast.Recurrent

module
public import Splice

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-- A graph with g vertices. A path starting at q(a) carries the seed's
masked east through the M symbols beginning at a. Every path from q(a)
of at most M symbols occurs in some full history under the same centre.
The graph, paths, and histories need not be uniform in M. -/
def InnerGraph (a M g : Nat) : Prop :=
  ∃ (edge : Fin g → Bool → Fin g → Prop) (q : Nat → Fin g),
    (∀ j, a ≤ j → j < a+M → edge (q j) (cell j 0 || cell j 1) (q (j+1))) ∧
    ∀ n ≤ a+M, ∀ r : Nat → Fin g, ∀ z : Nat → Bool, r a = q a →
      (∀ j, a ≤ j → j < n → edge (r j) (z j) (r (j+1))) →
      ∃ y, Orbit y ∧ ∀ j, a ≤ j → j < n →
        y (j-a) 0 = cell j 0 ∧ (y (j-a) 0 || y (j-a) 1) = z j

private theorem graphSwap {a M g t u n : Nat}
    {edge : Fin g → Bool → Fin g → Prop} {q : Nat → Fin g}
    (path : ∀ j, a ≤ j → j < a+M → edge (q j) (cell j 0 || cell j 1) (q (j+1)))
    (sound : ∀ k ≤ a+M, ∀ r : Nat → Fin g, ∀ z : Nat → Bool, r a = q a →
      (∀ j, a ≤ j → j < k → edge (r j) (z j) (r (j+1))) →
      ∃ y, Orbit y ∧ ∀ j, a ≤ j → j < k →
        y (j-a) 0 = cell j 0 ∧ (y (j-a) 0 || y (j-a) 1) = z j)
    (ht : a ≤ t) (hu : a ≤ u) (qt : t+n ≤ a+M) (qu : u+n ≤ a+M)
    (eq : q t = q u) :
    EastSplice a t u n := by
  let r := fun j => if j < t then q j else q (u+(j-t))
  let Y := fun j => cell j 0 || cell j 1
  let z := fun j => if j < t then Y j else Y (u+(j-t))
  have left (j : Nat) (hj : j ≤ t) : r j = q j := by
    by_cases e : j < t
    · simp [r,e]
    · rw [show j=t by omega]
      simp [r,eq]
  have walk : ∀ j, a ≤ j → j < t+n → edge (r j) (z j) (r (j+1)) := by
    intro j lo hi
    by_cases e : j < t
    · rw [left j (by omega),left (j+1) (by omega),show z j = Y j by simp [z,e]]
      exact path _ lo (by omega)
    · have e' : ¬ j+1 < t := by omega
      simp only [r,z,ite_eq_right e,ite_eq_right e',show u+(j+1-t)=u+(j-t)+1 by omega]
      exact path _ (by omega) (by omega)
  obtain ⟨y,hy,agree⟩ := sound _ qt r z (left _ ht) walk
  refine ⟨y,hy,fun j lo hi => (agree j lo hi).1,?_,?_⟩
  · intro j lo hi
    rw [(agree j lo (by omega)).2]
    simp [z,Y,hi]
  · intro i hi
    rw [(agree (t+i) (by omega) (by omega)).2]
    simp [z,Y,show ¬ t+i<t by omega]

private def tagged (g m : Nat) (l : List (Fin g)) :=
  l.flatMap fun s => (allLists m).map (fun w => (s,w))

private theorem tagCount (g m : Nat) (l : List (Fin g)) :
    (tagged g m l).length = l.length * 2^m := by
  induction l with
  | nil => simp [tagged]
  | cons s l ih =>
    unfold tagged at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,length_allLists,ih,
      List.length_cons,Nat.succ_mul]
    omega

private theorem tagCollision {g m S P : Nat} (q : Nat → Fin g) (hp : 0 < P) :
    ∃ t u, S ≤ t ∧ t < u ∧ u ≤ S+g*2^m*P ∧ P ∣ u-t ∧
      q t = q u ∧ Match t u m := by
  let idx := fun i => S+i*P
  let code := fun i => (q (idx i), (List.range m).map (fun j => cell (idx i+j) (-1)))
  let cap := g*2^m
  have some : ∃ i j, i < j ∧ j ≤ cap ∧ code i = code j := by
    apply Classical.byContradiction
    intro no
    have nd : ((List.range (cap+1)).map code).Nodup := by
      apply List.pairwise_map.mpr
      apply List.pairwise_lt_range.imp_of_mem
      intro i j _ hj ij e
      exact no ⟨i,j,ij,Nat.le_of_lt_succ (List.mem_range.mp hj),e⟩
    have sub : (List.range (cap+1)).map code ⊆ tagged g m (List.finRange g) := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      refine List.mem_flatMap.mpr ⟨q (idx i),List.mem_finRange _,?_⟩
      refine List.mem_map.mpr ⟨(code i).2,?_,rfl⟩
      simpa [code] using mem_allLists (code i).2
    have bad := nd.length_le_of_subset sub
    simp only [List.length_map,List.length_range,tagCount,List.length_finRange] at bad
    unfold cap at bad
    omega
  obtain ⟨i,j,lt,le,eq⟩ := some
  have x := Nat.mul_lt_mul_of_pos_right lt hp
  have y := Nat.mul_le_mul_right P le
  refine ⟨idx i,idx j,by unfold idx; omega,by unfold idx; omega,
    by unfold idx; exact Nat.add_le_add_left y _, ⟨j-i,?_⟩,congrArg Prod.fst eq,?_⟩
  · rw [Nat.mul_comm P,Nat.sub_mul]
    unfold idx
    omega
  · intro k hk
    have e := congrArg Prod.snd eq
    simp only [code] at e
    exact List.map_inj_left.mp e k (List.mem_range.mpr hk)

/-- The graph needs to be sound only to the finite horizon. -/
theorem InnerGraph.exchange {a M g S P m : Nat} (h : InnerGraph a M g)
    (late : a ≤ S) (hp : 0 < P) (room : 2*(S+g*2^m*P) ≤ a+M) :
    ∃ t u, S ≤ t ∧ t < u ∧ 2*u ≤ a+M ∧ P ∣ u-t ∧
      Match t u m ∧ EastSplice a t u u ∧ EastSplice a u t u := by
  obtain ⟨edge,q,path,sound⟩ := h
  obtain ⟨t,u,st,lt,up,hp',eq,match0⟩ := tagCollision (S:=S) (m:=m) q hp
  exact ⟨t,u,st,lt,by omega,hp',match0,
    graphSwap path sound (by omega) (by omega) (by omega) (by omega) eq,
    graphSwap path sound (by omega) (by omega) (by omega) (by omega) eq.symm⟩

/-- For arbitrarily cheap graphs, all the lookback to a can be used.
The graph hypothesis means M/g is unbounded across the available horizons. -/
theorem Full.graphAperiodic {D N a : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F)
    (memory : Nat → Nat) (within : ∀ t ≥ N, memory t ≤ t-a)
    (label : Nat → Bool)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (graphs : ∀ B, ∃ g M, InnerGraph a M g ∧ B*g ≤ M)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply Full.exchangeAperiodic hd loss memory within label keep _ ep
  intro S P hp
  let i := S+a
  let c := 2^(D-1)*P
  obtain ⟨g,M,h,b⟩ := graphs (2*(i+c))
  have pos : 0 < g := by
    obtain ⟨_,q,_⟩ := h
    exact Nat.zero_lt_of_lt (q 0).isLt
  have room : 2*(i+g*2^(D-1)*P) ≤ a+M := by
    have z := Nat.le_mul_of_pos_right i pos
    rw [Nat.mul_assoc 2, Nat.add_mul, Nat.mul_comm c g] at b
    rw [Nat.mul_assoc g]
    change 2*(i+g*c) ≤ a+M
    omega
  obtain ⟨t,u,st,lt,_,div,ini,x,y⟩ := h.exchange (by unfold i; omega) hp room
  exact ⟨t,u,by unfold i at *; omega,lt,div,ini,x,y⟩

end Ruliology.CellularAutomata.Rule30DiagonalReversal

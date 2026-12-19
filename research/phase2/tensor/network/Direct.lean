module
public import Chain
public import FourLog

/-!
# A fixed complementary pair survives every clock under growing lookback

Under an eventual centre period, one and the same pair of oriented records
has compulsory occurrences at matching residues for every modulus, as
late as desired. The observer can even be selected by clock phase.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
open Rule30Jen

private theorem opposite {v w D n : Nat} (hd : 0 < D) (hn : D-1 ≤ n)
    (hv : n ≤ v) (hw : n ≤ w) (patch : SamePatch n cell v cell w)
    (white : cell v 0 = false) (diff : cell v (-1) ≠ cell w (-1)) :
    aligned D w = flip (aligned D v) := by
  funext j
  have ne := Full.separate (F:=fun r => r j) hd (fullOfDual hd (fun _ => rfl))
    hn hv hw patch white diff
  exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ ne

private theorem needed {m : Nat → Nat} {v w D n : Nat}
    (deep : D-1 ≤ m v) (cost : m v ≤ n) (hv : n ≤ v) (hw : n ≤ w)
    (patch : SamePatch n cell v cell w) (white : cell v 0 = false)
    (diff : cell v (-1) ≠ cell w (-1)) : Required D m v :=
  ⟨deep,by omega,white,(firstEastError_iff orbit_cell (by omega) white).mpr
    fun settled => diff (Determined.sound orbit_cell orbit_cell (settled.mono cost hv) patch hw)⟩

theorem reverseAt {D A : Nat} (hd : 1 ≤ D) (ep : EventuallyPeriodic (fun t => cell t 0))
    {m : Nat → Nat} (lo : ∀ t, D-1 ≤ m t) (hi : ∀ t, m t ≤ 4*t.log2+A)
    (p N : Nat) (pos : 0 < p) :
    ∃ r : Record D, Together (Required D m) p N r (flip r) := by
  obtain ⟨S,Q,hq,cycle⟩ := ep
  let T := S+N
  let P := p*Q
  have hp : 0 < P := Nat.mul_pos pos hq
  have per : ∀ t ≥ T, cell (t+P) 0 = cell t 0 :=
    fun t g => periodic_mul (f:=fun t => cell t 0) cycle p t (by unfold T at g;omega)
  let c := 2*T+48*P
  let b := c+A+1
  let n := 1564*b
  let K := 24*2^(390*b)
  have bound : 24 * 63^n ≤ K * 53^n := by
    unfold n K
    rw [Nat.mul_assoc 24,Nat.pow_mul 63,Nat.pow_mul 2,Nat.pow_mul 53,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left block1564 _)
  have cost (t : Nat) (h : T+n ≤ t) (u : t < 2*(T+K*P)) : m t ≤ n := by
    have g : 0 < t := by unfold n b at h; omega
    have ht : t.log2 < 390*b+c := by
      apply (Nat.log2_lt (by omega)).mpr
      rw [Nat.pow_add]
      have z := Nat.le_mul_of_pos_left T (Nat.pow_pos (by decide) : 0 < 2^(390*b))
      calc
        t < 2*(T+K*P) := u
        _ ≤ 2^(390*b)*c := by
          unfold c K
          rw [Nat.mul_add (2^(390*b)),Nat.mul_left_comm (2^(390*b)) 2 T,
            Nat.mul_left_comm (2^(390*b)) 48 P,Nat.mul_assoc 24]
          omega
        _ ≤ 2^(390*b)*2^c := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
    have := hi t
    unfold n b at *
    omega
  have safe : Separates N m (fun t => cell t (-1)) := fun _ _ _ _ _ _ _ _ _ _ _ h => h
  obtain ⟨v,w,a,l,u,e,f,z,d,_⟩ := growingSeparation safe hp per
    (by unfold T; omega) (sevenCap per bound) cost
  have cw : cell w 0 = false := by
    have j := f.1 0 (by omega) 0 (by omega)
    simp at j
    exact j.symm.trans z
  have vn : n ≤ v := Nat.le_trans (Nat.le_add_left _ _) a
  have wn : n ≤ w := Nat.le_trans vn (Nat.le_of_lt l)
  have g : v % p = w % p := by
    obtain ⟨k,hk⟩ := Nat.dvd_trans (show p ∣ P from Nat.dvd_mul_right _ _) e
    have h : v+p*k=w := by omega
    exact (show (v+p*k)%p = v%p from by simp).symm.trans (congrArg (· % p) h)
  have av := cost v a (by omega)
  have aw := cost w (Nat.le_trans a (Nat.le_of_lt l)) u
  have hN : N ≤ v := by unfold T at a; omega
  exact ⟨aligned D v,v,w,hN,by omega,needed (lo v) av vn wn f z d,
    needed (lo w) aw wn vn f.symm cw (Ne.symm d),g,rfl,
    opposite hd (Nat.le_trans (lo v) av) vn wn f z d⟩

theorem fixedPair {D A : Nat} (hd : 1 ≤ D) (ep : EventuallyPeriodic (fun t => cell t 0))
    {m : Nat → Nat} (lo : ∀ t, D-1 ≤ m t) (hi : ∀ t, m t ≤ 4*t.log2+A) :
    ∃ r : Record D, Persistent (Required D m) r (flip r) := by
  obtain ⟨p,N,pos,h⟩ := stabilize D (Required D m)
  obtain ⟨r,e⟩ := reverseAt hd ep lo hi p N pos
  exact ⟨r,(h p N pos (Nat.dvd_refl _) (Nat.le_refl _) _ _).mp e⟩

/-- Even the observer and its depth may be scheduled by the proposed clock.
Both are evaluated anew at every phase. -/
theorem phased {A : Nat} (ep : EventuallyPeriodic (fun t => cell t 0))
    {m : Nat → Nat} (hi : ∀ t, m t ≤ 4*t.log2+A)
    {p N : Nat} (pos : 0 < p)
    (d : Nat → Nat) (F : ∀ a, AlignedReadout (d a + 1))
    (ok : ∀ a, Full.Lossless (F a))
    (bit : Nat → Bool) :
    ∃ v ≥ N, cell v 0 = false ∧ FirstEastError (m v) cell v ∧
      F (v%p) (aligned (d (v%p)+1) v) ≠ bit (v%p) := by
  apply Classical.byContradiction
  intro no
  let D := (List.range p |>.map d |>.sum)+1
  have maxd (t : Nat) : d (t%p)+1 ≤ D := by
    have e : d (t%p) ∈ (List.range p).map d :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ pos),rfl⟩
    have bound (x : Nat) (xs : List Nat) (h : x ∈ xs) : x ≤ xs.sum := by
      induction xs with
      | nil => simp at h
      | cons a ys ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl|j
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih j) (Nat.le_add_left _ _)
    exact Nat.succ_le_succ (bound _ _ e)
  let m' := fun t => m t + D
  have low (t) : D-1 ≤ m' t := by unfold m'; omega
  have high (t) : m' t ≤ 4*t.log2 + (A+D) := by unfold m'; have := hi t; omega
  obtain ⟨r,v,w,l,k,x,y,s,a,b⟩ := reverseAt (D:=D) (by unfold D;omega) ep low high p N pos
  have neededAt (t : Nat) (h : Required D m' t) :
      cell t 0 = false ∧ FirstEastError (m t) cell t := by
    obtain ⟨_,l,z,g⟩ := h
    have small : m t ≤ m' t := Nat.le_add_right _ _
    refine ⟨z,(firstEastError_iff orbit_cell (by omega) z).mpr fun u => ?_⟩
    exact (firstEastError_iff orbit_cell l z).mp g (u.mono small l)
  have agree (t : Nat) (late : N ≤ t) (h : Required D m' t) :
      F (t%p) (aligned (d (t%p)+1) t) = bit (t%p) :=
    Classical.byContradiction fun bad => no ⟨t,late,(neededAt _ h).1,(neededAt _ h).2,bad⟩
  have av := agree _ l x
  have aw := agree _ k y
  rw [←s] at aw
  have rev : aligned (d (v%p)+1) w = fun j => !aligned (d (v%p)+1) v j := by
    funext j
    have r' : aligned D w = flip (aligned D v) := by rw [a,b]
    exact congrFun r' ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (maxd v))⟩
  have z := (neededAt v x).1
  have mv := maxd v
  have du := Full.dualAtOpen (by omega : 0 < d (v%p)+1) (ok (v%p))
    (Nat.le_trans (by omega : d (v%p)+1-1 ≤ D-1) x.1) x.2.1 z
    ((firstEastError_iff orbit_cell x.2.1 z).mp x.2.2.2)
  rw [rev,du,av] at aw
  exact (by decide : ∀ b : Bool, (!b) ≠ b) _ aw

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Network

module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal
public import Ruliology.CellularAutomata.Rule30SevenCellChannel

/-!
# A larger growing memory by the seven-cell channel

Apply the diagonal recovery theorem with the seven-cell bound of bair82.
The latter is used only in sevenCap. In a block of 1564 ticks its growth
factor is at most 2 to the power 390. Four ticks of history per binary digit of
the current time therefore fit strictly inside the available horizon.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal

open Rule30Jen Rule30Realization Rule30SevenCellChannel

private theorem segmentLength (f : Nat → Bool) (s n : Nat) : (segment f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [segment,ih]

private theorem segmentEq (f : Nat → Bool) (s t n : Nat) :
    segment f s n = segment f t n ↔ ∀ i < n, f (s+i) = f (t+i) := by
  induction n generalizing s t with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,segment,List.cons.injEq,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      cases i with
      | zero => exact a
      | succ j =>
        rw [show s+j.succ=s+1+j by omega,show t+j.succ=t+1+j by omega]
        exact b j (by omega)
    · intro e
      refine ⟨e 0 (by omega),fun i hi => ?_⟩
      rw [show s+1+i=s+(i+1) by omega,show t+1+i=t+(i+1) by omega]
      exact e (i+1) (by omega)

private theorem listCollision {K : Nat} (f : Nat → List Bool) (candidates : List (List Bool))
    (bound : candidates.length ≤ K) (cover : ∀ i, f i ∈ candidates) :
    ∃ i j, i < j ∧ j ≤ K ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have nod : ((List.range (K+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj ij e
    exact no ⟨i,j,ij,Nat.le_of_lt_succ (List.mem_range.mp hj),e⟩
  have sub : (List.range (K+1)).map f ⊆ candidates := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact cover i
  have bad := nod.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at bad
  omega

/-- A common centre word and its following bit convert a masked eastern
history into a western word. The seven-cell count therefore applies at
every start phase. -/
theorem sevenCap {T P n K d : Nat} (per : ∀ t ≥ T, cell (t+P) 0 = cell t 0)
    (bound : 24 * 63^n ≤ K * 53^n) : Cap T P n K d := by
  intro S hs _ a
  let c := fun k => cell k 0
  let z := fun k => cell k 0 || cell k 1
  obtain ⟨cand,len,cover⟩ := genuine_channel_bound (segment c S n)
  rw [segmentLength] at len cover
  have b : cand.length ≤ K :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans len bound) (Nat.pow_pos (by decide))
  have fixed (i j : Nat) : c (S+a i*P+j) = c (S+j) := by
    rw [Nat.add_right_comm]
    exact periodic_mul (f:=c) per (a i) _ (by omega)
  have mem (i : Nat) : segment z (S+a i*P) n ∈ cand := by
    have h := cover seed (S+a i*P)
    have e₀ : (fun k => evol seed k 0) = c := by funext k; simp [c,evol_seed]
    have e₁ : (fun k => evol seed k 0 || evol seed k 1) = z := by funext k; simp [z,evol_seed]
    rw [e₀,e₁] at h
    exact h ((segmentEq c _ _ n).mpr (fun j _ => fixed i j))
  obtain ⟨i,j,lt,le,e⟩ := listCollision (fun i => segment z (S+a i*P) n) cand b mem
  refine ⟨i,j,lt,le,fun k hk => ?_⟩
  have h := (segmentEq z _ _ n).mp e k hk
  have g := (fixed i (k+1)).trans (fixed j (k+1)).symm
  change cell (S+a i*P+k) (0-1) = cell (S+a j*P+k) (0-1)
  rw [cell_left _ 0,cell_left _ 0,Nat.add_assoc (S+a i*P),Nat.add_assoc (S+a j*P)]
  change (c (S+a i*P+(k+1)) ^^ z (S+a i*P+k)) =
    (c (S+a j*P+(k+1)) ^^ z (S+a j*P+k))
  rw [g,h]

private theorem deadline {T P t m : Nat} (pos : 0 < t)
    (up : t < 2*(T+24*2^m*P)) : t.log2 < m+(2*T+48*P) := by
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.pow_add]
  have h := Nat.le_mul_of_pos_left T (Nat.pow_pos (by decide) : 0 < 2^m)
  calc
    t < 2*(T+24*2^m*P) := up
    _ ≤ 2^m*(2*T+48*P) := by
      rw [Nat.mul_add (2^m), Nat.mul_left_comm (2^m) 2 T, Nat.mul_left_comm (2^m) 48 P,
        Nat.mul_assoc 24]
      omega
    _ ≤ 2^m*2^(2*T+48*P) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Any rational memory rate a/b below a certified reciprocal channel
exponent r/q is admissible. The budget only has to hold eventually. -/
theorem sevenLogAperiodic {N A a b r q : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (key : 63^r ≤ 2^q * 53^r) (rate : a*q < b*r)
    (safe : Separates N memory label)
    (growth : ∀ t ≥ N, b * memory t ≤ a * Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply growingAperiodic safe _ ep
  intro T P hT _ _ per
  let C := 2*T+48*P
  let m := a*C+A+1
  have slack : a*(q*m+C)+A ≤ b*(r*m) := by
    have h := Nat.mul_le_mul_right m rate
    rw [Nat.succ_mul] at h
    rw [Nat.mul_add a (q*m), ← Nat.mul_assoc a q m, ← Nat.mul_assoc b r m]
    unfold m at *
    omega
  have bud : 24 * 63^(r*m) ≤ 24*2^(q*m)*53^(r*m) := by
    rw [Nat.mul_assoc 24, Nat.pow_mul 63, Nat.pow_mul 2, Nat.pow_mul 53, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key _)
  refine ⟨r*m,24*2^(q*m),sevenCap per bud,?_⟩
  intro t lo up
  have g := growth t (by omega)
  have hb : 0 < b := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt rate)
  have ht : t.log2 ≤ q*m+C := by
    by_cases e : t = 0
    · simp [e]
    · exact Nat.le_of_lt (deadline (Nat.pos_of_ne_zero e) up)
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans g (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left a ht) _) slack)) hb

set_option exponentiation.threshold 2000 in
/-- Integer witness that 1564 ticks cost at most 390 channel bits,
using the rate comparison from Rule30DrivenSevenCell.quad_key. The
full count for m blocks is bounded by 24 times 2 to the power 390m. -/
theorem block1564 : 63^1564 ≤ 2^390 * 53^1564 := by
  exact Nat.le_of_ble_eq_true rfl

/-- Four times the binary logarithm plus arbitrary additive overhead. -/
theorem fourLogAperiodic {N A : Nat} {memory : Nat → Nat} {label : Nat → Bool}
    (safe : Separates N memory label)
    (growth : ∀ t ≥ N, memory t ≤ 4 * Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply sevenLogAperiodic (a:=4) (b:=1) (A:=A) block1564 (by decide) safe _ ep
  intro t ht
  simpa using growth t ht

/-- Black and already determined dates may carry arbitrary labels.
The memory may vary with time. Neither a fixed omission decision nor
self-duality on the whole Boolean cube is needed. -/
theorem Full.fourLogFreeLabelsAperiodic {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ 4 * Nat.log2 t + A)
    (label : Nat → Bool)
    (keep : ∀ v ≥ N, cell v 0 = false → ¬Determined (memory v) cell v →
      label v = F (aligned D v))
    (ep : EventuallyPeriodic (fun t => cell t 0)) : ¬ EventuallyPeriodic label := by
  apply fourLogAperiodic (N:=N) (A:=A+D) (memory:=fun v => max (memory v) (D-1)) _ _ ep
  · intro v w n lv lw hv hw mv mw p white diff
    change max (memory v) (D-1) ≤ n at mv
    change max (memory w) (D-1) ≤ n at mw
    have mv : memory v ≤ n ∧ D-1 ≤ n := by omega
    have mw : memory w ≤ n ∧ D-1 ≤ n := by omega
    have other : cell w 0 = false := by
      have h := p.1 0 (by omega) 0 (by omega)
      change cell (v-0) 0 = cell (w-0) 0 at h
      simpa using h.symm.trans white
    have left : ¬Determined (memory v) cell v := fun h =>
      diff ((h.mono mv.1 hv).sound orbit_cell orbit_cell p hw)
    have right : ¬Determined (memory w) cell w := fun h =>
      diff ((h.mono mw.1 hw).sound orbit_cell orbit_cell p.symm hv).symm
    rw [keep v lv white left,keep w lw other right]
    exact Full.separate hd loss mv.2 hv hw p white diff
  · intro t ht
    have := growth t ht
    omega

/-- A verified implementation, valid in particular at unbounded logarithmic memory. -/
theorem EastSearch.fourLogFlag {D N A : Nat} {F : AlignedReadout D}
    (hd : 1 ≤ D) (loss : Full.Lossless F) (memory : Nat → Nat)
    (growth : ∀ t ≥ N, memory t ≤ 4 * Nat.log2 t + A)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => flag (memory v) cell v || alignedMask F v) := by
  apply Full.fourLogFreeLabelsAperiodic hd loss memory growth _ _ ep
  intro v hv white no
  have h : flag (memory v) cell v = false := by
    cases q : flag (memory v) cell v
    · rfl
    · exact (no ((flag_iff_determined orbit_cell _ _).mp q)).elim
  simp [h,alignedMask,white]

end Ruliology.CellularAutomata.Rule30DiagonalReversal

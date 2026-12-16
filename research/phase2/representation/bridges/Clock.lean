import Aggregate
import Ruliology.CellularAutomata.Rule30DiagramAutomaticity

/-!
The right clock survives the projection to 101 marks. The first mark
that breaks a dyadic period is at most one place beyond the first cell
breaking it. Even the block sums carry a predictable bit of the clock.
Applications to automaticity use the kernel definitions and slice
argument of Trevor Cappallo.
-/
namespace PhaseTwo.Clock
open PhaseTwo.Signed PhaseTwo.Aggregate Ruliology.CellularAutomata
open Rule30RightPeriods Rule30DiagramAutomaticity

def marks (t j : Nat) := mark (row t) j

private theorem power (r : Nat) : ∃ a : Int, (3:Int)^(2^(r+1):Nat) = 1+8*a := by
  induction r with
  | zero => exact ⟨1, by decide⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨2*a+8*a*a, ?_⟩
    rw [Nat.pow_succ 2 (r+1), Int.pow_mul, ha]
    grind

theorem mark_period {j h : Nat} (hp : Per j h) :
    PerF (fun t => marks t j) h := by
  intro t
  match j with
  | 0 => simp [marks, mark, hole, prev]
  | 1 => simp [marks, mark, hole, prev]
  | j+2 =>
    unfold marks mark
    simp only [prev, row, hp t, per_mono hp t, per_mono (per_mono hp) t]

private theorem mark_prefix (t n : Nat) :
    ∃ z : Int, PhaseTwo.Signed.B t = PhaseTwo.Signed.read (marks t) n + 2^n*z := by
  by_cases e : n ≤ 2*t+1
  · exact suffix _ _ _ e
  have z (i : Nat) (hi : 2*t+1 ≤ i) : marks t i = false := by
    have hi' : row t i = false := R_lt (by omega)
    simp [marks, mark, hole, hi']
  refine ⟨0, ?_⟩
  rw [pad (marks t) (2*t+1) n (by omega) z]; rw [Int.mul_zero, Int.add_zero]; rfl

theorem correction_mod (t u n h : Nat)
    (e : ∀ k i, k < h → i < n → marks (t+k) i = marks (u+k) i) :
    (2:Int)^n ∣ corrections t h - corrections u h := by
  induction h with
  | zero => simp [corrections]
  | succ h ih =>
    obtain ⟨z,hz⟩ := ih fun k i hk hi => e k i (by omega) hi
    obtain ⟨a,ha⟩ := mark_prefix (t+h) n
    obtain ⟨b,hb⟩ := mark_prefix (u+h) n
    have same : ∀ m, m ≤ n →
        PhaseTwo.Signed.read (marks (t+h)) m = PhaseTwo.Signed.read (marks (u+h)) m := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih' =>
        intro le
        rw [PhaseTwo.Signed.read, PhaseTwo.Signed.read, ih' (by omega),
          e h m (by omega) (by omega)]
    rw [same n (by omega)] at ha
    refine ⟨3*z+a-b, ?_⟩
    rw [corrections, corrections, ha, hb,
      show corrections t h = corrections u h + 2^n*z by omega]
    grind

/-- Two consecutive block sums distinguish two different ways of
paying for a missing period. -/
theorem two_blocks (r j t : Nat) (hp : Per j (2^(r+1))) (hn : ¬ Per (j+1) (2^(r+1))) :
    let h := 2^(r+1)
    let delta := corrections (t+h) h - corrections t h
    (Per (j+2) (2^((r+1)+1)) → ∃ z : Int, delta = 2^(j+1)*(2*z+1)) ∧
    (¬ Per (j+2) (2^((r+1)+1)) → (2:Int)^(j+2) ∣ delta) := by
  let h := 2^(r+1)
  let delta := corrections (t+h) h - corrections t h
  obtain ⟨d,hd⟩ := mismatch j h hp hn t
  obtain ⟨a,ha⟩ := power r
  have e₀ := jump t h
  have e₁ := jump (t+h) h
  rw [show (3:Int)^h = _ from ha] at e₀ e₁
  have er : X (t+h+h)-X t + 2*delta = ((1+8*a)+1)*(X (t+h)-X t) := by
    unfold delta
    grind
  let k := d+4*a*d+2*a
  have q : X (t+2^((r+1)+1))-X t + 2*delta = 2^(j+2)*(2*k+1) := by
    rw [show t+2^((r+1)+1) = t+h+h by rw [Nat.pow_succ 2 (r+1)]; unfold h; omega,
        er,hd,Int.pow_succ _ (j+1)]
    unfold k
    grind
  constructor
  · intro e
    obtain ⟨u,hu⟩ := prefix_whole (t+2^((r+1)+1)) (j+3)
    obtain ⟨v,hv⟩ := prefix_whole t (j+3)
    rw [prefix_agree t _ _ e] at hu
    rw [hu,hv,Int.pow_succ _ (j+2),Int.pow_succ _ (j+1)] at q
    change ∃ z : Int, delta = 2^(j+1)*(2*z+1)
    exact ⟨k-u+v, by grind⟩
  · intro e
    obtain ⟨u,hu⟩ := mismatch (j+1) _ (per_step hp) e t
    rw [hu] at q
    change (2:Int)^(j+2) ∣ delta
    exact ⟨k-u, by grind⟩


/-- Difference of successive block sums of length h. -/
def change (t h : Nat) := corrections (t+h) h - corrections t h

private theorem join (t h : Nat) :
    corrections t (h+h) = 3^h * corrections t h + corrections (t+h) h := by
  have f := jump t (h+h)
  rw [← Nat.add_assoc, jump (t+h), jump t h, Int.pow_add] at f
  grind

private theorem pair_change (t h : Nat) :
    change (t+h+h) h - change t h =
      change t (h+h) - (3^h+1)*(change t h + change (t+h) h) := by
  unfold change
  rw [join t h, join (t+(h+h)) h, ← Nat.add_assoc]
  grind

private theorem alternating (r j t : Nat) (hj : 1 ≤ j)
    (hp : Per j (2^(r+1))) (hn : ¬Per (j+1) (2^(r+1)))
    (e : ¬Per (j+2) (2^((r+1)+1))) :
    let h := 2^(r+1)
    ∃ z : Int, change (t+h+h) h - change t h = 2^(j+2)*(2*z+1) := by
  let h := 2^(r+1)
  obtain ⟨u,hu⟩ := (two_blocks r j t hp hn).2 e
  obtain ⟨v,hv⟩ := (two_blocks r j (t+h) hp hn).2 e
  obtain ⟨z,hz⟩ := (two_blocks (r+1) (j+1) t (per_step hp) e).1 (no_three hj hp hn e)
  have eq : change t (h+h) = 2^(j+2)*(2*z+1) := by
    rw [show h+h = 2^((r+1)+1) by rw [Nat.pow_succ 2 (r+1)]; unfold h; omega]
    exact hz
  obtain ⟨a,ha⟩ := power r
  change change t h = 2^(j+2)*u at hu
  change change (t+h) h = 2^(j+2)*v at hv
  refine ⟨z-(1+4*a)*(u+v), ?_⟩
  rw [pair_change, eq, hu, hv, ha]
  grind

/-- At the first ordinary disagreement d every block boundary carries
one of two exact readings. Either the bit at depth d changes every
time or the next bit of the difference alternates at lag 2h. -/
theorem clock (r t : Nat) :
    let h := 2^(r+1)
    let d := Rule30ConeCube.d (r+1)
    (Per (d+1) (2*h) ∧ ∃ z : Int, change t h = 2^d*(2*z+1)) ∨
    (¬Per (d+1) (2*h) ∧ (2:Int)^(d+1) ∣ change t h ∧
      ∃ z : Int, change (t+2*h) h - change t h = 2^(d+1)*(2*z+1)) := by
  let d := Rule30ConeCube.d (r+1)
  have hp := Rule30ConeCube.per_below_d (r+1)
  have hn := Rule30ConeCube.not_per_d (r+1)
  have lo : 1 ≤ d := (Rule30ConeCube.d_spec (r+1)).1
  obtain ⟨j,hj⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  change Per (d-1) _ at hp
  change ¬Per d _ at hn
  rw [hj, Nat.add_sub_cancel] at hp
  rw [hj] at hn
  have pos : 1 ≤ j := by
    by_cases hj0 : j = 0
    · subst j
      exact absurd (per_one r) hn
    omega
  dsimp only
  rw [show Rule30ConeCube.d (r+1) = _ from hj,
    show 2*2^(r+1) = 2^((r+1)+1) by rw [Nat.pow_succ 2 (r+1)]; omega]
  by_cases e : Per (j+2) (2^((r+1)+1))
  · exact Or.inl ⟨e,(two_blocks r j t hp hn).1 e⟩
  right
  refine ⟨e,(two_blocks r j t hp hn).2 e,?_⟩
  rw [show t + 2^((r+1)+1) = t + 2^(r+1) + 2^(r+1) by rw [Nat.pow_succ 2 (r+1)]; omega]
  exact alternating r j t pos hp hn e

#print axioms clock

/-- Four successive h-tick sums.  The depth j+1 is the first point
at which the underlying row loses the proposed period h. -/
theorem four_blocks (r j t : Nat) (hj : 1 ≤ j)
    (hp : Per j (2^(r+1))) (hn : ¬ Per (j+1) (2^(r+1))) :
    let h := 2^(r+1)
    ∃ s : Nat, s < 3 ∧ ¬ (2:Int)^(j+3) ∣
      corrections (t+(s+1)*h) h - corrections (t+s*h) h := by
  let h := 2^(r+1)
  have neq : (2:Int)^(j+1) ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  by_cases e : Per (j+2) (2^((r+1)+1))
  · obtain ⟨k,hk⟩ := (two_blocks r j t hp hn).1 e
    refine ⟨0,by decide,?_⟩
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero t, hk]
    rintro ⟨v,hv⟩
    rw [Int.pow_succ _ (j+2),Int.pow_succ _ (j+1),
        Int.mul_assoc,Int.mul_assoc] at hv
    have := Int.eq_of_mul_eq_mul_left neq hv
    omega
  obtain ⟨k,hk⟩ := alternating r j t hj hp hn e
  by_cases z : (2:Int)^(j+3) ∣ change t h
  · refine ⟨2,by decide,?_⟩
    rw [Nat.succ_mul 2, ← Nat.add_assoc, show t+2*2^(r+1) = t+h+h by unfold h; omega]
    change ¬ (2:Int)^(j+3) ∣ change (t+h+h) h
    intro q
    obtain ⟨v,hv⟩ := Int.dvd_sub q z
    rw [hk,Int.pow_succ _ (j+2),Int.mul_assoc] at hv
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) hv
    omega
  exact ⟨0,by decide,by rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero]; exact z⟩

#print axioms four_blocks

/-- One of three 101 diagonals must witness the missing period.
The conclusion holds for every choice of the starting time. -/
theorem three_marks (r j t : Nat) (hj : 1 ≤ j)
    (hp : Per j (2^(r+1))) (hn : ¬ Per (j+1) (2^(r+1))) :
    let h := 2^(r+1)
    ∃ s i : Nat, s < 3*h ∧ j < i ∧ i ≤ j+3 ∧ marks (t+s+h) i ≠ marks (t+s) i := by
  let h := 2^(r+1)
  obtain ⟨s,hs,bad⟩ := four_blocks r j t hj hp hn
  apply Classical.byContradiction
  intro hno
  apply bad
  apply correction_mod
  intro k i hk hi
  change marks (t+(s+1)*h+k) i = marks (t+s*h+k) i
  rw [Nat.succ_mul, show t+(s*h+h)+k = t+(s*h+k)+h by omega,
      show t+s*h+k = t+(s*h+k) by omega]
  by_cases e : i ≤ j
  · exact mark_period (per_mono_le e hp) _
  have sl := Nat.mul_le_mul_right h (show s ≤ 2 by omega)
  change k < h at hk
  exact Classical.byContradiction fun ne =>
    hno ⟨s*h+k, i, by change s*h+k < 3*h; omega, by omega, by omega, ne⟩

private theorem witness (t j h : Nat) (hj : 1 ≤ j) (hh : 0 < h) (hp : Per j h) :
    ∃ s, s < h ∧ row (t+s) j = true := by
  let a := (j+1)/2
  let z := a+t*h-t
  have le : t ≤ a+t*h := by
    have := Nat.mul_le_mul_left t hh
    omega
  refine ⟨z%h, Nat.mod_lt _ hh, ?_⟩
  have m := Nat.mod_add_div z h
  rw [Nat.mul_comm h (z/h)] at m
  have e : t+z%h+z/h*h = a+t*h := by unfold z at *; omega
  unfold row
  rw [← (hp.mul (z/h)) (t+z%h), e, hp.mul t a]
  exact R_half hj

/-- The first mark disagreement at lag h is at d or d+1, where
d = j+1 is the first ordinary disagreement.  Either the mark at d
already breaks period h, or the mark at d+1 even breaks period 2h. -/
theorem two_marks (r j t : Nat) (hj : 1 ≤ j)
    (hp : Per j (2^(r+1))) (hn : ¬ Per (j+1) (2^(r+1))) :
    let h := 2^(r+1)
    (∃ s, s < h ∧ marks (t+s+h) (j+1) ≠ marks (t+s) (j+1)) ∨
    (∃ s, s < 2*h ∧ marks (t+s+2*h) (j+2) ≠ marks (t+s) (j+2)) := by
  let h := 2^(r+1)
  by_cases e : Per (j+2) (2^((r+1)+1))
  · left
    apply Classical.byContradiction
    intro no
    obtain ⟨k,hk⟩ := (two_blocks r j t hp hn).1 e
    have div : (2:Int)^(j+2) ∣ corrections (t+h) h - corrections t h := by
      apply correction_mod
      intro s i hs hi
      rw [show t+h+s = t+s+h by omega]
      by_cases l : i ≤ j
      · exact mark_period (per_mono_le l hp) _
      rw [show i = j+1 by omega]
      exact Classical.byContradiction fun ne => no ⟨s,hs,ne⟩
    obtain ⟨u,hu⟩ := div
    rw [Int.pow_succ _ (j+1)] at hu
    have neq : (2:Int)^(j+1) ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
    change corrections (t+h) h - corrections t h = 2^(j+1)*(2*k+1) at hk
    rw [hk,Int.mul_assoc] at hu
    have := Int.eq_of_mul_eq_mul_left neq hu
    omega
  right
  obtain ⟨s,hs,black⟩ := witness t j h hj (Nat.two_pow_pos _) hp
  have phase : ∃ u, u < 2*h ∧ row (t+u) j = true ∧ row (t+u) (j+1) = false := by
    cases z : row (t+s) (j+1) with
    | false => exact ⟨s, by omega, black, z⟩
    | true =>
      refine ⟨s+h, by omega, ?_, ?_⟩
      · rw [← Nat.add_assoc]; exact (hp _).trans black
      rw [← Nat.add_assoc]
      have zz : Rule30Diagonals.R (j+1) (t+s) = true := z
      exact (antiperiod hp hn _).trans (by simp [zz])
  obtain ⟨u,hu,b,w⟩ := phase
  refine ⟨u, hu, ?_⟩
  have pow : 2*h = 2^((r+1)+1) := by rw [Nat.pow_succ 2 (r+1)]; unfold h; omega
  have a : row (t+u+2*h) (j+2) = !row (t+u) (j+2) := by
    rw [pow]; exact antiperiod (per_step hp) e _
  have p : row (t+u+2*h) (j+1) = false := by
    rw [pow]; exact ((per_step hp) _).trans w
  have q : row (t+u+2*h) j = true := ((hp.mul 2) _).trans b
  change marks (t+u+2*h) (j+2) ≠ marks (t+u) (j+2)
  simp [marks, mark, hole, prev, a, p, q, b, w]

#print axioms two_blocks
#print axioms two_marks

/-- A dyadic period of the 101 marks to depth m forces an ordinary
period at most twice as long at every depth through m. -/
theorem transfer (r m : Nat)
    (hm : ∀ i, i ≤ m → PerF (fun t => marks t i) (2^(r+1))) :
    Per m (2^((r+1)+1)) := by
  obtain ⟨j,hp,hn⟩ := last_period (2^(r+1)) (Nat.two_pow_pos _)
  have hj : 1 ≤ j := by
    by_cases z : j = 0
    · subst j
      exact absurd (per_one r) hn
    omega
  by_cases small : m ≤ j+1
  · exact per_mono_le small (per_step hp)
  rcases two_marks r j 0 hj hp hn with ⟨s,_,ne⟩|⟨s,_,ne⟩
  · exact absurd (hm (j+1) (by omega) (0+s)) ne
  exact absurd ((hm (j+2) (by omega)).mul 2 (0+s)) ne

/-- The loss of a factor of two at h = 2 cannot be removed:
all marks through depth 3 vanish, but diagonal 3 is black at tick 2. -/
theorem sharp :
    (∀ t i, i ≤ 3 → marks t i = false) ∧ ¬Per 3 2 := by
  constructor
  · intro t i hi
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl <;>
      simp [marks, mark, hole, prev, row, R_two_eq_one, Rule30Diagonals.R_zero]
  intro hp
  have h := hp 0
  have b := R_half (j := 3) (by decide)
  change Rule30Diagonals.R 3 2 = true at b
  rw [Nat.zero_add,b,R_init (by decide)] at h
  contradiction

#print axioms three_marks
#print axioms transfer
#print axioms sharp

/-! Transfer of Cappallo's kernel obstruction from the full spacetime
diagram to the indicator of its horizontal 101 words. -/

private theorem shared (L : List (Nat → Nat → Bool)) :
    ∃ E, ∀ g ∈ L, (∃ k, PerF (fun t => g t 0) (2^k)) → PerF (fun t => g t 0) (2^E) := by
  induction L with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons g L ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases z : ∃ n, PerF (fun t => g t 0) (2^n)
    · obtain ⟨n,hn⟩ := z
      refine ⟨k+n, fun f hf e => ?_⟩
      rcases List.mem_cons.mp hf with rfl|hf
      · exact perF_pow_mono hn (by omega)
      exact perF_pow_mono (hk f hf e) (by omega)
    refine ⟨k, fun f hf e => ?_⟩
    rcases List.mem_cons.mp hf with rfl|hf
    · exact absurd e z
    exact hk f hf e

theorem slice_bound {b : Nat} (hb : 0 < b) (fin : FiniteKernel b marks) :
    ∃ E, ∀ e j, j < b^e → PerF (fun t => marks t j) (b^e * 2^E) := by
  obtain ⟨L,w⟩ := fin
  obtain ⟨E,hE⟩ := shared L
  refine ⟨E, fun e j hj t => ?_⟩
  have p : 0 < b^e := Nat.pow_pos hb
  obtain ⟨g,hg,eq⟩ := w e (t % b^e) j (Nat.mod_lt t p) hj
  have val (m : Nat) : g m 0 = marks (b^e*m+t%b^e) j := by simpa using (eq m 0).symm
  have add (m k : Nat) : g (m+k) 0 = marks (b^e*m+t%b^e + b^e*k) j := by
    rw [val, Nat.mul_add, Nat.add_right_comm]
  have periodic : PerF (fun t => g t 0) (2^j) := by
    intro m
    change g (m+2^j) 0 = g m 0; rw [add, val]
    exact (mark_period (per_R_periodic j)).mul (b^e) _
  have same : g (t/b^e + 2^E) 0 = g (t/b^e) 0 := hE g hg ⟨j,periodic⟩ _
  rwa [add, val, Nat.div_add_mod] at same

/-- A finite kernel of the mark diagram in radix 2^v times an odd
number forces an exponential lower bound on the doubling depths. -/
theorem ordinary_periods {v o : Nat} (ho : o % 2 = 1)
    (fin : FiniteKernel (2^v*o) marks) :
    ∃ E, ∀ e m, m < (2^v*o)^e → Per m (2^(v*e+E)) := by
  obtain ⟨E,hE⟩ := slice_bound (Nat.mul_pos (Nat.two_pow_pos v) (by omega)) fin
  refine ⟨E+2, fun e m hm => ?_⟩
  rw [show v*e+(E+2) = ((v*e+E)+1)+1 by omega]
  apply transfer
  intro i hi
  have a := hE e i (by omega)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm, ← Nat.pow_add] at a
  have b' := (mark_period (per_R_periodic i)).mul (2^(v*e+E))
  have c := PerF.gcd _ _ a b'
  rw [Nat.gcd_mul_left, ((coprime_two_of_odd ho).pow e i).gcd_eq_one, Nat.mul_one] at c
  exact perF_pow_mono c (by omega)

/-- The mark diagram has infinite b-kernel outside powers of two. -/
theorem infinite_kernel {b : Nat} (hb : 0 < b) (hpow : ∀ v, b ≠ 2^v) :
    ¬FiniteKernel b marks := by
  obtain ⟨v,o,ho,rfl⟩ := exists_two_pow_mul_odd b hb
  have ho3 : 3 ≤ o := by
    have ne : o ≠ 1 := fun h => hpow v (by rw [h, Nat.mul_one])
    omega
  intro fin
  obtain ⟨E,hE⟩ := ordinary_periods ho fin
  have hk := big_index (v := v) (E := E) ho3
  have pos := Nat.two_pow_pos (v*(E+2)+E+1)
  exact not_per_small (by omega) hk (hE (E+2) ((2^v*o)^(E+2)-1) (by omega))

theorem not_automatic {b : Nat} (hb : 2 ≤ b) (hpow : ∀ v, b ≠ 2^v) :
    ¬IsAutomatic2D b marks :=
  fun h => infinite_kernel (by omega) hpow (finiteKernel_of_isAutomatic2D hb h)

/-- The remaining radices impose the same depth growth test on the
mark diagram as on the full single-seed diagram. -/
theorem exponential_depth {v : Nat} (hv : 1 ≤ v) (fin : FiniteKernel (2^v) marks) :
    ∃ E, ∀ k, 2^k ≤ Rule30ConeCube.d (k+E) := by
  obtain ⟨E,hE⟩ := ordinary_periods (o := 1) (v := v) rfl (by simpa using fin)
  simp only [Nat.mul_one, ← Nat.pow_mul] at hE
  refine ⟨v+E, fun k => ?_⟩
  let e := k/v + 1
  have mul : k ≤ v*e ∧ v*e ≤ k+v := by
    have := Nat.div_add_mod k v
    have := Nat.mod_lt k hv
    unfold e
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let m := Rule30ConeCube.d (k+(v+E))
  apply Nat.not_lt.mp
  intro lt
  have small : m < 2^(v*e) := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) mul.1)
  exact Rule30ConeCube.not_per_d _ ((hE e m small).pow_mono (by omega))

#print axioms infinite_kernel
#print axioms not_automatic
#print axioms exponential_depth
end PhaseTwo.Clock

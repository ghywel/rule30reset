import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective

/-! Reading the ends and the white interior of ordinary shrinking triangles at one site. -/
namespace PhaseTwo.TriangleCount
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- The two horizontally adjacent cells at i and i+1 are both white. -/
def pair (x : Int → Bool) (i : Int) (t : Nat) : Bool :=
  !(evol x t i || evol x t (i+1))

/-- One of the two white pairs incident at j is present. -/
def edgeHit (x : Int → Bool) (j : Int) (t : Nat) : Bool :=
  xor (pair x (j-1) t) (pair x j t)

theorem edgeHit_iff_rise (x : Int → Bool) (j : Int) (t : Nat) :
    edgeHit x j t = true ↔ evol x t j = false ∧ evol x (t+1) j = true := by
  simp only [edgeHit,pair,evol,show j-1+1=j by omega]
  cases evol x t (j-1) <;> cases evol x t j <;> cases evol x t (j+1) <;> decide

/-- Count occurrences in [a,a+n), starting with the event at a. -/
def count (z : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (z a).toNat + count z (a+1) n

private theorem count_last (z : Nat → Bool) (a n : Nat) :
    count z a (n+1) = count z a n + (z (a+n)).toNat := by
  induction n generalizing a with
  | zero => simp [count]
  | succ n ih =>
    change (z a).toNat + count z (a+1) (n+1) =
      ((z a).toNat + count z (a+1) n) + (z (a+(n+1))).toNat
    rw [ih (a+1),show a+1+n=a+(n+1) by omega,Nat.add_assoc]

theorem sliding_counts (z : Nat → Bool) (a p : Nat) :
    count z (a+1) p = count z a p ↔ z (a+p)=z a := by
  have hl := count_last z a p
  rw [count] at hl
  cases b : z (a+p) <;> cases c : z a <;> simp [b,c,Bool.toNat] at * <;> omega

/-- Each consecutive window of length P eventually has the same endpoint count
whenever the named column has period P. -/
theorem periodic_endpoint_counts (x : Int → Bool) (j : Int) (T P : Nat)
    (hp : ∀ t, T≤t → evol x (t+P) j = evol x t j) :
    ∀ t, T≤t → count (edgeHit x j) t P = count (edgeHit x j) T P := by
  have ep (t : Nat) (ht : T≤t) : edgeHit x j (t+P) = edgeHit x j t := by
    apply Bool.eq_iff_iff.mpr
    rw [edgeHit_iff_rise,edgeHit_iff_rise,hp _ ht,show t+P+1=t+1+P by omega,hp (t+1) (by omega)]
  have eq (k : Nat) : count (edgeHit x j) (T+k) P = count (edgeHit x j) T P := by
    induction k with
    | zero => rfl
    | succ k ih => exact ((sliding_counts _ (T+k) P).mpr (ep _ (by omega))).trans ih
  intro t ht
  simpa only [Nat.add_sub_of_le ht] using eq (t-T)

/-- If the named column is periodic, the oriented two-white base on its east must be aperiodic. -/
theorem east_pair_aperiodic {x : Int → Bool} {lo : Int} (black : x lo=true)
    (left : ∀ i, i<lo → x i=false) (j : Int)
    (periodic : EventuallyPeriodic (fun t => evol x t j)) :
    ¬ EventuallyPeriodic (pair x j) := by
  rintro ⟨T,P,pos,h⟩
  apply Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic black left j periodic
  refine ⟨T,P,pos,fun t ht => ?_⟩
  have eq := congrArg Bool.not (h t ht)
  simpa [pair,Rule30FiniteMaskedJen.orCol] using eq

/-- Read white/black when determined, or pass the reading one tick into the future. -/
def label (x : Int → Bool) (j : Int) (t : Nat) : Option Bool :=
  if pair x (j-1) t || pair x j t then some false
  else if pair x (j+1) t || pair x j (t+1) then some true
  else none

private theorem local_label (l c r f : Bool) :
    match (if !(l || c) || !(c || r) then some false
      else if !(r || f) || !(rule l c r || rule c r f) then some true else none) with
    | some b => c=b
    | none => c=rule l c r := by
  cases l <;> cases c <;> cases r <;> cases f <;> rfl

theorem label_read (x : Int → Bool) (j : Int) (t : Nat) :
    match label x j t with
    | some b => evol x t j=b
    | none => evol x t j=evol x (t+1) j := by
  simpa [label,pair,evol,show j-1+1=j by omega,show j+1-1=j by omega] using
    local_label (evol x t (j-1)) (evol x t j) (evol x t (j+1)) (evol x t (j+1+1))

theorem first_label (x : Int → Bool) (j : Int) (a n : Nat) (b : Bool)
    (empty : ∀ k, k<n → label x j (a+k)=none) (hit : label x j (a+n)=some b) :
    evol x a j=b := by
  induction n generalizing a with
  | zero =>
    have h := label_read x j a
    simpa [show label x j a=some b by simpa using hit] using h
  | succ n ih =>
    have eq := label_read x j a
    simp [show label x j a=none by simpa using empty 0 (by omega)] at eq
    apply eq.trans
    apply ih (a+1)
    · intro k hk
      simpa [Nat.add_assoc,Nat.add_comm k 1] using empty (k+1) (by omega)
    · simpa [Nat.add_assoc,Nat.add_comm n 1] using hit

/-- The horizontal base of a centred white triangle of radius h. -/
def base (x : Int → Bool) (j : Int) (t h : Nat) :=
  ∀ p : Int, j-h≤p → p≤j+h → evol x t p=false

private theorem wide_step (x : Int → Bool) (j : Int) (t h : Nat) :
    base x j t (h+1) ↔ (evol x t j=false ∧ evol x t (j+1)=false) ∧ base x j (t+1) h := by
  constructor
  · intro wide
    refine ⟨⟨wide j (by omega) (by omega),wide (j+1) (by omega) (by omega)⟩,?_⟩
    intro p l r
    simp [evol,wide (p-1) (by omega) (by omega),wide p (by omega) (by omega),
      wide (p+1) (by omega) (by omega),rule]
  · rintro ⟨⟨hc,he⟩,next⟩
    have fill (k : Nat) (bound : k≤h) : base x j t (k+1) := by
      induction k with
      | zero =>
        have a := next j (by omega) (by omega)
        have w : evol x t (j-1)=false := by simpa [evol,rule,hc,he] using a
        intro p l r
        have : p=j-1 ∨ p=j ∨ p=j+1 := by omega
        obtain h | h | h := this <;> simpa [h] using (by first | exact w | exact hc | exact he : _)
      | succ k ih =>
        have inner := ih (by omega)
        let u : Int := j-(k+1:Nat)
        let v : Int := j+(k+1:Nat)
        have a := next u (by dsimp [u]; omega) (by dsimp [u];omega)
        have b := next v (by dsimp [v];omega) (by dsimp [v];omega)
        have w : evol x t (u-1)=false := by
          simpa [evol,rule,inner u (by dsimp [u];omega) (by dsimp [u];omega),
             inner (u+1) (by dsimp [u];omega) (by dsimp [u];omega)] using a
        have e : evol x t (v+1)=false := by
          simp [evol,rule,inner (v-1) (by dsimp [v];omega) (by dsimp [v];omega),
            inner v (by dsimp [v];omega) (by dsimp [v];omega)] at b
          exact b
        intro p l r
        by_cases west : p=u-1
        · exact west ▸ w
        by_cases east : p=v+1
        · exact east ▸ e
        exact inner p (by dsimp [u] at west; omega) (by dsimp [v] at east; omega)
    exact fill h (by omega)

theorem base_iff_columns (x : Int → Bool) (j : Int) (t h : Nat) :
    base x j t h ↔ (∀ k, k≤h → evol x (t+k) j=false) ∧
      (∀ k, k<h → evol x (t+k) (j+1)=false) := by
  induction h generalizing t with
  | zero =>
    constructor
    · intro w
      exact ⟨fun k hk => by simpa [show k=0 by omega] using w j (by omega) (by omega),
        fun k hk => by omega⟩
    · rintro ⟨c,e⟩ p l r
      simpa [show p=j by omega] using c 0 (by omega)
  | succ n ih =>
    rw [wide_step,ih]
    constructor
    · rintro ⟨⟨c,e⟩,c',e'⟩
      constructor
      · intro k hk
        cases k with
        | zero => exact c
        | succ k => simpa [Nat.add_assoc,Nat.add_comm 1 k] using c' k (by omega)
      · intro k hk
        cases k with
        | zero => exact e
        | succ k => simpa [Nat.add_assoc,Nat.add_comm 1 k] using e' k (by omega)
    · rintro ⟨c,e⟩
      exact ⟨⟨c 0 (by omega),e 0 (by omega)⟩, fun k hk => by
        simpa [Nat.add_assoc,Nat.add_comm k 1] using c (k+1) (by omega), fun k hk => by
        simpa [Nat.add_assoc,Nat.add_comm k 1] using e (k+1) (by omega)⟩

/-- Birth means the centred base cannot extend one row upward and one cell on both sides. -/
def born (x : Int → Bool) (j : Int) (a h : Nat) :=
  base x j (a+1) h ∧ ¬ base x j a (h+1)

theorem primitive_cap (x : Int → Bool) (j : Int) (a h : Nat) (pos : 0<h)
    (birth : born x j a h) : evol x a j=true ∧ ∀ k, k≤h → evol x (a+1+k) j=false := by
  obtain ⟨w,missing⟩ := birth
  refine ⟨?_,((base_iff_columns ..).mp w).1⟩
  cases c : evol x a j
  · exfalso
    have east := w (j+1) (by omega) (by omega)
    simp [evol,rule,show j+1-1=j by omega,c] at east
    exact missing ((wide_step ..).mpr ⟨⟨c,east.1⟩,w⟩)
  · rfl

private theorem phase_agree (f : Nat → Bool) (T P : Nat)
    (hp : ∀ t, T≤t → f (t+P)=f t) {a b : Nat}
    (ha : T≤a) (hb : T≤b) (residue : a%P=b%P) : f a=f b := by
  have jumps (t : Nat) (ht : T≤t) (n : Nat) : f (t+P*n)=f t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,hp _ (by omega),ih]
  have meet : a+P*(b/P)=b+P*(a/P) := by
    have e := Nat.mod_add_div a P
    have g := Nat.mod_add_div b P
    omega
  rw [←jumps a ha (b/P),meet,jumps b hb (a/P)]

/-- A full period is impossible if one primitive birth's forced whites meet
the phase of another birth's black cap, however far apart the observations are. -/
theorem phase_conflict (x : Int → Bool) (j : Int) (T P a b h d k : Nat)
    (first : born x j a h) (second : born x j b d) (hh : 0<h) (hd : 0<d)
    (ha : T≤a+1+k) (hb : T≤b) (inside : k≤h) (phase : (a+1+k)%P=b%P) :
    ¬ (∀ t, T≤t → evol x (t+P) j=evol x t j) := by
  intro hp
  have meet := phase_agree (fun t => evol x t j) T P hp ha hb phase
  have white := (primitive_cap x j a h hh first).2 k inside
  have black := (primitive_cap x j b d hd second).1
  exact Bool.noConfusion (white.symm.trans (meet.trans black))

theorem aperiodic_of_phase_conflicts (x : Int → Bool) (j : Int)
    (events : ∀ T P : Nat, 0<P → ∃ a b h d k : Nat,
      born x j a h ∧ born x j b d ∧ 0<h ∧ 0<d ∧ T≤a+1+k ∧ T≤b ∧
      k≤h ∧ (a+1+k)%P=b%P) : ¬ EventuallyPeriodic (fun t => evol x t j) := by
  rintro ⟨T,P,hp,law⟩
  obtain ⟨a,b,h,d,k,f,s,p,q,l,r,i,m⟩ := events T P hp
  exact phase_conflict x j T P a b h d k f s p q l r i m law

/-- Comparing counts in whole windows suffices. Individual endpoint timings
inside the two windows need not be supplied. -/
theorem aperiodic_of_endpoint_counts (x : Int → Bool) (j : Int)
    (events : ∀ T P : Nat, 0<P → ∃ a b, T≤a ∧ T≤b ∧
      count (edgeHit x j) a P ≠ count (edgeHit x j) b P) :
    ¬ EventuallyPeriodic (fun t => evol x t j) := by
  rintro ⟨T,P,hp,law⟩
  obtain ⟨a,b,ha,hb,diff⟩ := events T P hp
  exact diff ((periodic_endpoint_counts x j T P law a ha).trans
    (periodic_endpoint_counts x j T P law b hb).symm)

private theorem rise_between (f : Nat → Bool) (w b : Nat) (wb : w≤b) (hw : f w=false) (hb : f b=true) :
    ∃ t, w≤t ∧ t<b ∧ f t=false ∧ f (t+1)=true := by
  induction b with
  | zero =>
    have eq : w=0 := by omega
    rw [eq,hb] at hw
    contradiction
  | succ b ih =>
    by_cases le : w≤b
    · cases h : f b with
      | false => exact ⟨b,le,by omega,h,hb⟩
      | true =>
        obtain ⟨t,l,r,z,o⟩ := ih le h
        exact ⟨t,l,by omega,z,o⟩
    · have eq : w=b+1 := by omega
      simp_all

private theorem seed_hit (t : Nat) :
    edgeHit seed 0 t=true ↔ Rule30Prize.center t=false ∧ Rule30Prize.center (t+1)=true := by
  simp [edgeHit_iff_rise,evol_seed,Rule30Prize.center]

/-- At the actual centre, in every interval [a,4a) after time zero, a nontrivial
white spatial interval has the centre as exactly one of its endpoints. -/
theorem endpoint_in_window (a : Nat) (ha : 1≤a) :
    ∃ t, a≤t ∧ t<4*a ∧ edgeHit seed 0 t=true := by
  obtain ⟨w,l,r,hw⟩ := Rule30CenterRuns.exists_white a ha
  obtain ⟨b,l',r',hb⟩ := Rule30CenterRuns.exists_black' w (by omega)
  obtain ⟨t,lo,hi,z,o⟩ := rise_between _ w b l' hw hb
  exact ⟨t,by omega,by omega,(seed_hit t).mpr ⟨z,o⟩⟩

/-- Combining the published black- and white-run bounds sharpens the interval:
from a ≥ 64 there is a lateral contact with 5*t ≤ 16*a+4. -/
theorem endpoint_in_short_window (a : Nat) (ha : 64≤a) :
    ∃ t, a≤t ∧ 5*t ≤16*a+4 ∧ edgeHit seed 0 t=true := by
  let L := (3*a+12)/5+1
  obtain ⟨i,il,hw⟩ := Rule30SettledBarrierEffective.exists_white_in_window_effective
    2 (by decide) a L (by exact ha) (by dsimp [L]; omega)
  obtain ⟨b,l,r,hb⟩ := Rule30CenterRuns.exists_black_three (a+i) (by omega)
  obtain ⟨t,lo,hi,z,o⟩ := rise_between _ (a+i) b l hw hb
  refine ⟨t,by omega,?_,(seed_hit t).mpr ⟨z,o⟩⟩
  dsimp [L] at il
  omega

end PhaseTwo.TriangleCount

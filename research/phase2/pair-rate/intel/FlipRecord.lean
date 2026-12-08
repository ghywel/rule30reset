import Ruliology.CellularAutomata.Rule30LightCone
import Ruliology.CellularAutomata.Rule30Coupled

/-! Pivotal inputs of a finite adjacent-column word, identified with the
historical westward reach of one physical flip. Time zero is included. -/
namespace FlipRecord

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30LightCone (evol_flip_leftmost evol_window)
open Rule30Jen (rule)
open Rule30Ether (drv drv_col0 drv_init)
abbrev Row := Int → Bool

def flip (x : Row) (j : Int) (q : Int) := if q = j then !(x q) else x q
def shifted (x : Row) (j q : Int) := x (q+j)

def pairWord (x : Row) (L : Nat) (t : Fin (L+1)) :=
  (evol x t (-1), evol x t 0)

/-- The record is at least j if a single flip at zero has been heard at or
west of -j by tick L. This allows the front to have retreated by tick L. -/
def reached (x : Row) (L j : Nat) : Prop :=
  ∃ t ≤ L, ∃ p : Int, p ≤ -(j:Int) ∧ evol (flip x 0) t p ≠ evol x t p

theorem confined_left {x y : Row} {q : Int} {L : Nat}
    (start : ∀ p, p ≤ q → x p = y p)
    (edge : ∀ t ≤ L, evol x t q = evol y t q) :
    ∀ t ≤ L, ∀ p ≤ q, evol x t p = evol y t p := by
  intro t
  induction t with
  | zero => intro _ p hp; exact start p hp
  | succ t ih =>
    intro ht p hp
    by_cases eq : p=q
    · simpa [eq] using edge (t+1) ht
    · simp only [evol, ih (by omega) (p-1) (by omega),
        ih (by omega) p hp, ih (by omega) (p+1) (by omega)]

theorem shift_evol (x : Row) (j : Int) (t : Nat) (p : Int) :
    evol (shifted x j) t p = evol x t (p+j) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [evol, ih, show p-1+j=p+j-1 by omega, show p+1+j=p+j+1 by omega]

theorem flip_shift (x : Row) (j : Int) :
    flip (shifted x j) 0 = shifted (flip x j) j := by
  funext p
  by_cases h : p=0 <;> simp [flip,shifted,h, show p+j=j ↔ p=0 by omega]

/-- Exact bit-by-bit identification. Translation is needed before taking
expectations; different j's need not use the same recentered background. -/
theorem eastern_pivotal_iff (x : Row) (L j : Nat) (pos : 0<j) :
    pairWord (flip x j) L ≠ pairWord x L ↔ reached (shifted x j) L j := by
  have start : ∀ p : Int, p ≤ 0 → flip x j p = x p := by
    intro p hp; simp [flip, show p ≠ (j:Int) by omega]
  constructor
  · intro hp
    apply Classical.byContradiction
    intro noHit
    apply hp
    funext t
    apply Prod.ext
    all_goals
      apply Classical.byContradiction
      intro ne
    · apply noHit
      refine ⟨t.val, by omega, -1-(j:Int), by omega, ?_⟩
      simpa only [pairWord,flip_shift,shift_evol,Int.sub_add_cancel] using ne
    · apply noHit
      refine ⟨t.val, by omega, 0-(j:Int), by omega, ?_⟩
      simpa only [pairWord,flip_shift,shift_evol,Int.sub_add_cancel] using ne
  · rintro ⟨t,ht,p,hp,ne⟩ eq
    have edge (s : Nat) (hs : s ≤ L) : evol (flip x j) s 0 = evol x s 0 :=
      congrArg Prod.snd (congrFun eq ⟨s,by omega⟩)
    apply ne
    rw [flip_shift,shift_evol,shift_evol]
    exact confined_left start edge t ht (p+j) (by omega)

/-- All L+2 other inputs inside the adjacent-pair cone are pivotal on
every single background. Each has a path directly to a westernmost foot. -/
theorem western_pivotal (x : Row) (L : Nat) (j : Int)
    (low : -(L:Int)-1 ≤ j) (high : j ≤ 0) : pairWord (flip x j) L ≠ pairWord x L := by
  intro eq
  by_cases hj : j=0
  · subst j
    have h := congrArg Prod.snd (congrFun eq ⟨0,by omega⟩)
    change flip x 0 0 = x 0 at h
    simp [flip] at h
  · let t := (-1-j).toNat
    have loc : (-1:Int)-t=j := by dsimp [t]; omega
    have phys := evol_flip_leftmost (x:=x) (x':=flip x j) t (-1)
      (fun q h _ => by simp [flip,show q≠j by omega])
      (by simp [loc,flip])
    have h := congrArg Prod.fst (congrFun eq ⟨t,by dsimp [t]; omega⟩)
    change evol (flip x j) t (-1) = evol x t (-1) at h
    rw [h] at phys
    cases evol x t (-1) <;> simp_all

theorem pair_local (x y : Row) (L : Nat)
    (same : ∀ q : Int, -(L:Int)-1 ≤ q → q ≤ (L:Int) → x q = y q) :
    pairWord x L = pairWord y L := by
  funext t
  exact Prod.ext (evol_window (fun q h k => same q (by omega) (by omega)))
    (evol_window (fun q h k => same q (by omega) (by omega)))

def centre (x : Row) (t : Nat) := evol x t 0
def gate (c : Nat → Bool) (x : Row) (t : Nat) :=
  c t || drv c (fun i => x (i:Int)) t 1

private theorem driver_prefix {c e start : Nat → Bool} {T : Nat}
    (eq : ∀ t ≤ T, c t = e t) : ∀ t ≤ T, ∀ p, drv c start t p = drv e start t p := by
  intro t
  induction t with
  | zero =>
    intro _ p
    cases p with
    | zero => simpa only [drv_col0] using eq 0 (by omega)
    | succ p => rfl
  | succ t ih =>
    intro ht p
    cases p with
    | zero => simpa only [drv_col0] using eq (t+1) ht
    | succ p => simp only [drv,ih (by omega)]

private theorem next_from_gate (x : Row) (t : Nat) :
    centre x (t+1) = xor (evol x t (-1)) (gate (centre x) x t) := by
  change xor (evol x t (-1)) (evol x t 0 || evol x t 1) = _
  have he : evol x t 1 = drv (centre x) (fun i => x (i:Int)) t 1 :=
    Rule30Coupled.right_eq_drv x t 1
  rw [he]
  rfl

/-- For starts sharing their initial western half, the two gates fed
the first centre agree for L readings exactly when the two *physical*
centres agree through age L. Both gates use the same external drive. -/
theorem common_drive_iff {x y : Row} (west : ∀ p, p ≤ 0 → x p = y p) (L : Nat) :
    (∀ t < L, gate (centre x) x t = gate (centre x) y t) ↔
      (∀ t ≤ L, centre x t = centre y t) := by
  have sameDrive {k : Nat} (h : ∀ t ≤ k, centre x t = centre y t) :
      gate (centre x) y k = gate (centre y) y k := by
    unfold gate
    rw [h k (by omega), driver_prefix h k (by omega) 1]
  constructor
  · intro masks t
    have byAge (k : Nat) (limit : k ≤ L) : ∀ i ≤ k, centre x i = centre y i := by
      induction k with
      | zero => intro i hi; have := west 0 (by decide); simpa [show i=0 by omega,centre,evol] using this
      | succ k ih =>
        have past := ih (by omega)
        intro i hi
        by_cases old : i ≤ k
        · exact past i old
        · rw [show i=k+1 by omega, next_from_gate, next_from_gate,
              confined_left west past k (by omega) (-1) (by decide), masks k (by omega), sameDrive past]
    exact fun ht => byAge L (by omega) t ht
  · intro centres t ht
    have past : ∀ i ≤ t, centre x i = centre y i := fun i hi => centres i (by omega)
    have step := centres (t+1) (by omega)
    rw [next_from_gate,next_from_gate,confined_left west past t (by omega) (-1) (by decide)] at step
    rw [sameDrive past]
    exact Bool.xor_right_inj.mp step

end FlipRecord

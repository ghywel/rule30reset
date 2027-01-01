module

public import Rigidity

/-! The short-period exception on the full line, including its speed. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Hearing

theorem tile_ok (z : Int) : Full (tile z) := by
  have check : ∀ q : Nat, q < 28 →
      Q (q+6) = rule (Q (q+1)) (Q q) (Q ((q:Int)-1)) := by decide +kernel
  intro t i
  let q := ((z-i+6*t)%28).toNat
  rw [show tile z (t+1) i = Q (q+6) from phase (by unfold q; omega),
    check _ (by unfold q; omega)]
  unfold tile
  rw [phase (i := (q:Int)+1) (j := z-(i-1)+6*t) (by unfold q; omega),
    phase (i := (q:Int)-1) (j := z-(i+1)+6*t) (by unfold q; omega),
    phase (i := (q:Int)) (j := z-i+6*t) (by unfold q; omega)]

theorem tile_black (z : Int) (t : Nat) : tile z t (z-t) = true := by
  have check : ∀ j : Nat, j < 4 → Q (7*(j:Int)) = true := by decide +kernel
  exact (phase (j := 7*((t%4:Nat):Int)) (by omega)).trans (check _ (by omega))

def Through (x : Space) (z r : Int) (s : Nat) : Prop :=
  ∀ i, i ≤ r → ∀ t, s ≤ t → x t i = tile z t i

variable {x : Space} {z r a c : Int} {S T p : Nat}

/-- At a cut of phase 3 or 23 we spend a tick. At the intervening phases
    we can already identify the next cell at the current tick. -/
private theorem extend (hx : Full x) (u : Through x z r S) (d : Nat)
    (safe : let q := (z-(r+1)+6*S)%28
            (d = 0 ∧ (q ≤ 2 ∨ (4 ≤ q ∧ q ≤ 13) ∨ 24 ≤ q)) ∨
            (d = 1 ∧ (q = 3 ∨ q = 23))) :
    Through x z (r+1) (S+d) := by
  intro i hi t ht
  by_cases old : i ≤ r
  · exact u i old t (by omega)
  by_cases late : S+2 ≤ t
  · obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
    exact advance i s (fun k j _ => hx k j)
      (fun j h => u _ (by omega) _ (by omega)) (fun j h => u _ (by omega) _ (by omega))
  have check : ∀ q : Nat, q < 28 → ∀ m : Nat, m < 2 →
      (q ≤ 2 ∨ (4 ≤ q ∧ q ≤ 13) ∨ 24 ≤ q ∨ (m = 1 ∧ (q=3 ∨ q=23))) → ∀ b e,
      refute (fun k => Q (q+1+6*(k:Int))) (fun k => Q (q+2+6*(k:Int)))
        [false,true] m (Q (q+6*(m:Int))) 7 0 b e = true := by decide +kernel
  let q := ((z-i+6*S)%28).toNat
  have e (k : Nat) : x (S+k) (i-1) = Q (q+1+6*(k:Int)) := by
    rw [u _ (by omega) _ (by omega)]
    exact phase (by unfold q; omega)
  have f (k : Nat) : x (S+k) (i-1-1) = Q (q+2+6*(k:Int)) := by
    rw [u _ (by omega) _ (by omega)]
    exact phase (by unfold q; omega)
  have hit := refute_ok (u := fun k => Q (q+1+6*(k:Int))) (v := fun k => Q (q+2+6*(k:Int)))
    (x := fun k => x (S+k) i) (y := fun k => x (S+k) (i+1)) (z := fun k => x (S+k) (i+1+1))
    (by intro k; rw [← e,← f,← e,← Nat.add_assoc, hx,show i-1+1=i by omega])
    (by intro k; rw [← e,← Nat.add_assoc, hx])
    (by intro k; rw [← Nat.add_assoc,hx,show i+1-1=i by omega])
    (fun k => by simp) 7 0 (check q (by unfold q; omega) (t-S) (by omega)
      (by dsimp at safe; unfold q; omega) _ _)
  rw [show S+(t-S)=t by omega] at hit
  exact hit.trans (phase (by unfold q; omega))

private theorem align (hx : Full x) {b : Int} (u : Through x z b S)
    (span : let q := (z-(r+1)+6*S)%28
            (q = 3 ∧ r ≤ b+10) ∨ (q = 23 ∧ r ≤ b+5)) : Through x z r S := by
  dsimp at span
  have go (n : Nat) (hn : r ≤ b+n) : Through x z r S := by
    induction n generalizing b with
    | zero => exact fun i hi => u i (by omega)
    | succ n ih =>
      by_cases h : r ≤ b
      · exact fun i hi => u i (by omega)
      have v := extend hx u 0 (by dsimp; omega)
      exact ih v (by omega) (by omega)
  exact go (r-b).toNat (by omega)

private theorem six (hx : Full x) (u : Through x z r S)
    (cut : (z-(r+1)+6*S)%28 = 3 ∨ (z-(r+1)+6*S)%28 = 23) :
    Through x z (r+6) (S+1) :=
  align hx (extend hx u 1 (by dsimp; omega)) (by dsimp; omega)

/-- The loss of nine places covers all possible starting phases. -/
theorem expanding (hx : Full x) (u : Through x z c S) (n : Nat) :
    Through x z (c-9+6*n) (S+n) := by
  let q := (z-(c+1)+6*S)%28
  let b := if q ≤ 13 then c+q-3 else c+q-23
  have hb : c-9 ≤ b := by unfold b q; split <;> omega
  have h : ((z-(b+1)+6*S)%28 = 3 ∧ b ≤ c+10) ∨
      ((z-(b+1)+6*S)%28 = 23 ∧ b ≤ c+5) := by unfold b q; split <;> omega
  have iterate : Through x z (b+6*n) (S+n) := by
    induction n with
    | zero => simpa using align (r := b) hx u h
    | succ n ih =>
      rw [show b+6*((n+1:Nat):Int)=b+6*n+6 by omega]
      exact six (S := S+n) hx ih (by omega)
  exact fun i hi => iterate i (by omega)

/-- Two columns with a common short period and a black left-moving diagonal
    force the same translated solution west of an advancing line.
    The first conjunct on the region retains the exact starting cut. -/
theorem full_rigidity (hx : Full x) (hp : 0 < p) (l : p < 36)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c) (f : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) :
    (p = 14 ∨ p = 28) ∧ ∃ z, Through x z c S ∧
      ∀ n : Nat, Through x z (c-9+6*n) (S+n) := by
  have side : LeftOf c x := fun t i _ => hx t i
  obtain ⟨P,z,U⟩ := short_half side hp l e f black
  have agree : Through x z c S := by
    intro i hi t ht
    have b := left_repeats side e f (c-i).toNat
    rw [show c-((c-i).toNat:Int) = i by omega] at b
    have per : x (t+28) i = x t i := by
      rcases P with rfl | rfl
      · exact (b (t+14) (by omega)).trans (b t ht)
      · exact b t ht
    rw [← per]
    exact (move_end (c := c+2) (fun r j _ => hx r j) U 2 i
      (by omega) (by omega) (t+28) (by omega)).trans (phase (by omega))
  exact ⟨P,z,agree,expanding hx agree⟩

/-- In particular, 28 cannot be a least period, even at a different fixed column. -/
theorem every_fourteen (hx : Full x) (hp : 0 < p) (l : p < 36)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c) (f : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) (i : Int) :
    (∃ s, ∀ t, s ≤ t → x (t+14) i = x t i) ∧
    ∀ s q, 0 < q → (∀ t, s ≤ t → x (t+q) i = x t i) → 14 ≤ q := by
  obtain ⟨_,z,_,up⟩ := full_rigidity hx hp l e f black
  let n := (i-c+9).toNat
  have ua := up n i (by unfold n; omega)
  constructor
  · exact ⟨S+n,fun t ht => (ua _ (by omega)).trans ((tile_period z t i).trans (ua t ht).symm)⟩
  · intro s q pos per
    exact tile_least z i (S+n+s) q pos (fun t ht =>
      (ua _ (by omega)).symm.trans ((per t (by omega)).trans (ua _ (by omega))))

end Ruliology.CellularAutomata.Rule30ShortPair

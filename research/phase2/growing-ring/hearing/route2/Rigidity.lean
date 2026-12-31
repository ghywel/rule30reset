module

public import Least

/-! What a short period of two neighbouring columns determines east of a black diagonal. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Jen Rule30Hearing

abbrev Space := Nat → Int → Bool
def Full (x : Space) := ∀ t i, x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1))

/-- One spatial period read from east to west. -/
def Q (d : Int) : Bool := keep (d%28).toNat 0

def tile (z : Int) (t : Nat) (i : Int) := Q (z-i+6*t)

theorem phase {i j : Int} (h : i%28=j%28) : Q i = Q j := by rw [Q,Q,h]

theorem keep_phase (j t : Nat) : keep j t = Q ((j:Int)+6*t) := by
  have check : ∀ a, a < 28 → ∀ b, b < 28 → keep a b = Q ((a:Int)+6*b) := by decide +kernel
  rw [show keep j t = keep (j%28) (t%28) from stay_congr (by omega) (by omega),
    check _ (by omega) _ (by omega)]
  exact phase (by omega)

theorem tile_period (z : Int) (t : Nat) (i : Int) : tile z (t+14) i = tile z t i :=
  phase (by omega)

theorem tile_least (z : Int) (i : Int) (T p : Nat) (pos : 0 < p)
    (per : ∀ t, T ≤ t → tile z (t+p) i = tile z t i) : 14 ≤ p := by
  have check : ∀ q, q < 28 → ∀ p : Nat, p < 14 → 0 < p →
      ¬(List.range 14).all (fun r => Q ((q:Nat) + (6*((r+p:Nat):Int))) == Q ((q:Nat)+6*(r:Int))) = true := by
    decide +kernel
  apply Nat.le_of_not_lt
  intro lt
  apply check ((z-i+6*T)%28).toNat (by omega) p lt pos
  apply List.all_eq_true.mpr
  intro r _
  apply beq_iff_eq.mpr
  exact (phase (j := z-i+6*((T+r+p:Nat):Int)) (by omega)).trans
    ((per (T+r) (by omega)).trans (phase (by omega)))

variable {c a z : Int} {x : Space} {S T p : Nat}

/-- Any two correct columns force a cell to the east two ticks later,
    regardless of the right continuation. -/
theorem advance (i : Int) (t : Nat)
    (st : ∀ u j, j ≤ i+1 → x (u+1) j = rule (x u (j-1)) (x u j) (x u (j+1)))
    (l : ∀ u, t ≤ u → x u (i-1) = tile z u (i-1))
    (ll : ∀ u, t ≤ u → x u (i-1-1) = tile z u (i-1-1)) :
    x (t+2) i = tile z (t+2) i := by
  have check : ∀ q : Nat, q < 28 → ∀ u v,
      refute (fun r => Q (q+1+6*(r:Int))) (fun r => Q (q+2+6*(r:Int)))
        [false,true] 2 (Q (q+12)) 7 0 u v = true := by decide +kernel
  let q := ((z-i+6*t)%28).toNat
  have e (r : Nat) : x (t+r) (i-1) = Q (q+1+6*(r:Int)) := by
    rw [l _ (by omega)]
    exact phase (by unfold q; omega)
  have f (r : Nat) : x (t+r) (i-1-1) = Q (q+2+6*(r:Int)) := by
    rw [ll _ (by omega)]
    exact phase (by unfold q; omega)
  have hit := refute_ok (u := fun r => Q (q+1+6*(r:Int))) (v := fun r => Q (q+2+6*(r:Int)))
    (x := fun r => x (t+r) i) (y := fun r => x (t+r) (i+1)) (z := fun r => x (t+r) (i+1+1))
    (by intro r; rw [← e,← f,← e,← Nat.add_assoc, st _ _ (by omega),show i-1+1=i by omega])
    (by intro r; rw [← e,← Nat.add_assoc, st _ _ (by omega)])
    (by intro r; rw [← Nat.add_assoc,st _ _ (by omega),show i+1-1=i by omega])
    (fun r => by simp) 7 0 (check q (by unfold q; omega) _ _)
  exact hit.trans (phase (by unfold q; omega))


/-- Short-period rigidity all the way up to the last two columns.
    The verdict holds from the assumed onset, even if the black diagonal starts later. -/
theorem short_half (hx : LeftOf c x) (hp : 0 < p) (l : p < 36)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c) (f : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) :
    (p = 14 ∨ p = 28) ∧ ∃ z : Int, ∀ i, i ≤ c-2 → ∀ t, S ≤ t → x t i = tile z t i := by
  obtain ⟨P,r,V,hr⟩ := outside_short hx hp l e f black
  let z := a+7*r
  let U := max (max (max S T) V) (a-c).toNat
  have per (i : Int) (hi : i ≤ c) (t : Nat) (ht : S ≤ t) : x (t+28) i = x t i := by
    have b := left_repeats hx e f (c-i).toNat
    rw [show c-((c-i).toNat:Int) = i by omega] at b
    rcases P with rfl | rfl
    · exact (b (t+14) (by omega)).trans (b t ht)
    · exact b t ht
  let ok (i : Int) := ∀ t, S ≤ t → x t i = tile z t i
  have far (i : Int) (hi : i ≤ a-U-28) : ok i := by
    intro t ht
    let u := U+(t+28-U%28)%28
    have hu : U ≤ u := by unfold u; omega
    have eq : t%28=u%28 := by unfold u; omega
    let k := (a-u-i).toNat
    have hki : a-u-(k:Int)=i := by unfold k u; omega
    have v := lanes_out hx (T := U) (by unfold U; omega)
      (fun j hj => black j (by unfold U at *; omega)) k u hu
    rw [hki,ln_local _ (fun i => decide (i%4 ≠ 0)) k u (u+r)
      (fun j _ => by rw [hr _ (by unfold U at *; omega),show u+j+r=u+r+j by omega]),
      (stay_ln k _).1] at v
    have d : stay k (u+r) = keep (k+u+r) (u+r) := stay_congr (by omega) rfl
    rw [d,keep_phase] at v
    exact (same_phase (f := fun j => x j i) (per i (by unfold U at *; omega))
      ht (show S ≤ u by unfold U at *; omega) eq).trans (v.trans (phase (by unfold z; omega)))
  have step (i : Int) (h : i ≤ c-2) (v : ok (i-1)) (w : ok (i-1-1)) : ok i := by
    intro t ht
    rw [← per i (by omega) t ht,show t+28=t+26+2 by omega]
    exact (advance (x := x) (z := z) i (t+26) (fun j m hm => hx j m (by omega))
      (fun j h => v j (by omega)) (fun j h => w j (by omega))).trans (phase (by omega))
  have all (k : Nat) : ∀ i, i ≤ c-2 → i ≤ a-U-28+k → ok i := by
    induction k with
    | zero => intro i _ hi; exact far i (by omega)
    | succ k ih =>
      intro i h hi
      exact step i h (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
  exact ⟨P,z,fun i hi => all (i-(a-U-28)).toNat i hi (by omega)⟩


/-- The template has no constant right boundary, even if the very last
    column before it is arbitrary. -/
private def survives (q : Int) (w : Bool) : Nat → Bool → Bool
  | 0,_ => true
  | n+1,b =>
    Q (q+6) == rule (Q (q+1)) (Q q) b && survives (q+6) w n (rule (Q q) b w)

theorem no_end (hx : LeftOf c x) (w : Bool)
    (wall : ∀ t, S ≤ t → x t c = w)
    (agree : ∀ i, i ≤ c-2 → ∀ t, T ≤ t → x t i = tile z t i) : False := by
  have limited : ∀ q : Nat, q < 28 → ∀ b w, survives q w 11 b = false := by decide +kernel
  have alive (n : Nat) (t : Nat) (q : Int) (ht : T ≤ t) (hs : S ≤ t)
      (hq : q%28 = (z-(c-2)+6*t)%28) : survives q w n (x t (c-1)) = true := by
    induction n generalizing t q with
    | zero => rfl
    | succ n ih =>
      have u : x t (c-2) = Q q := (agree _ (by omega) t ht).trans (phase hq.symm)
      have v : x t (c-2-1) = Q (q+1) := (agree _ (by omega) t ht).trans (phase (by omega))
      have u' : Q (q+6) = x (t+1) (c-2) :=
        (phase (by omega)).trans (agree _ (by omega) _ (by omega)).symm
      rw [survives,u',hx _ _ (by omega),show c-2+1=c-1 by omega,u,v,beq_self_eq_true,Bool.true_and]
      have r := hx t (c-1) (by omega)
      rw [show c-1-1=c-2 by omega,show c-1+1=c by omega,wall _ hs,u] at r
      rw [← r]
      exact ih (t+1) _ (by omega) (by omega) (by omega)
  let q := ((z-(c-2)+6*(S+T))%28).toNat
  have a := alive 11 (S+T) q (by omega) (by omega) (by unfold q; omega)
  rw [limited q (by unfold q; omega)] at a
  contradiction

theorem move_end (hx : LeftOf c x)
    (u : ∀ i, i ≤ a → ∀ t, T ≤ t → x t i = tile z t i)
    (n : Nat) : ∀ i, i ≤ a+n → i ≤ c-2 → ∀ t, T+2*n ≤ t → x t i = tile z t i := by
  induction n with
  | zero =>
    intro i l _ t h
    exact u i (by omega) t (by omega)
  | succ n ih =>
    intro i l r t h
    obtain ⟨v,rfl⟩ : ∃ v, t = v+2 := ⟨t-2,by omega⟩
    exact advance i v (fun k j hj => hx k j (by omega))
      (fun j hj => ih _ (by omega) (by omega) j (by omega))
      (fun j hj => ih _ (by omega) (by omega) j (by omega))

/-- Any repeating pair, at any distance west of either eventual constant wall.
    The moving black diagonal may start arbitrarily late. -/
theorem pair_min (hx : LeftOf c x) (w : Bool) {W : Nat} (wall : ∀ t, W ≤ t → x t c = w)
    {b : Int} (bc : b ≤ c) (hp : 0 < p)
    (e : ∀ t, S ≤ t → x (t+p) b = x t b) (f : ∀ t, S ≤ t → x (t+p) (b-1) = x t (b-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) : 36 ≤ p := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨_,z,F⟩ := short_half (c := b) (fun t i h => hx t i (by omega)) hp l e f black
  exact no_end (z := z) hx w wall (T := S+2*(c-b).toNat)
    (fun i hi => move_end hx F (c-b).toNat i (by omega) hi)


end Ruliology.CellularAutomata.Rule30ShortPair

import Ruliology.CellularAutomata.Rule30EtherDefectTransport
import Ruliology.CellularAutomata.Rule30DrivenLeft

/-! A shielding bound for the K122 gate beside a black-first alternating column.
    Coordinates are physical sites, with the driven column at site zero.
    The reference is the kit's spatial-period-seven, temporal-period-four ether. -/
namespace EtherGateShield

open Ruliology.CellularAutomata
open Rule30Ether Rule30EtherDefectTransport Rule30Jen

def ref (t p : Nat) : Bool := ether (3 + p) (1 + t)
def clock (t : Nat) : Bool := ref t 0

private theorem clock_phase (m s : Nat) : clock (4*m+s) = clock s := by
  apply ether_congr rfl
  omega

theorem clock_alternates (t : Nat) : clock t = decide (t % 2 = 0) := by
  have h := clock_phase (t/4) (t%4)
  rw [show 4*(t/4)+t%4 = t by omega] at h
  rw [h]
  have : t%4 < 4 := Nat.mod_lt _ (by decide)
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> first | (rw [show t%2 = 0 by omega]; decide) | (rw [show t%2 = 1 by omega]; decide)

private theorem ref_step : IsR30 ref := by
  intro t p
  unfold ref
  have h := ether_rule (3+(p+1)) (1+t)
  rw [ether_congr (j := 3+(p+1)+6) (j' := 3+p) (by omega) rfl] at h
  exact h

def Wall (x : Nat → Bool) : Prop :=
  x 1 = false ∧ x 2 = false ∧ x 3 = false ∧ x 4 = false ∧ x 5 = true ∧ x 6 = true

def Opens (x : Nat → Bool) : Prop := x 7 = false ∧ x 8 = false

/-- The local part of K122 used by shielding. A closed gate restores the wall,
    an open gate changes site 4, and site 3 follows the same four phases in either case. -/
private theorem local_block (x : Nat → Bool) (hw : Wall x) :
    (∀ s, s < 4 → drv clock x s 3 = wordAt w0001 (s+1)) ∧
    (¬ Opens x → Wall (drv clock x 4)) ∧
    (Opens x → drv clock x 4 4 = true) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hw
  have bits : ∀ s, s < 4 → drv clock x s 3 = wordAt w0001 (s+1) := by
    intro s hs
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [drv, clock, ref, rule, h1,h2,h3,h4,h5,h6, wordAt,w0001,ether,etherTable]
  refine ⟨bits, ?_, ?_⟩
  · intro h
    cases a : x 7 <;> cases b : x 8 <;>
      simp_all [Wall, Opens, drv, clock, ref, rule, ether, etherTable]
  · rintro ⟨a,b⟩
    simp [drv,clock,ref,rule,ether,etherTable,h1,h2,h3,h4,h5,h6,a,b]

private theorem shift_block {F : Nat → Nat → Bool} (hf : IsR30 F)
    (h0 : ∀ t, F t 0 = clock t) (m : Nat) :
    ∀ s p, F (4*m+s) p = drv clock (F (4*m)) s p := by
  intro s
  induction s with
  | zero =>
    intro p
    cases p with
    | zero => simpa [drv] using (h0 (4*m)).trans (by simpa using clock_phase m 0)
    | succ p => simp [drv]
  | succ s ih =>
    intro p
    cases p with
    | zero => rw [h0,drv_col0,clock_phase]
    | succ p =>
      change F ((4*m+s)+1) (p+1) = _
      rw [hf]
      simp only [ih,drv]

theorem wall_blocks {F : Nat → Nat → Bool} (hf : IsR30 F)
    (h0 : ∀ t, F t 0 = clock t) (n : Nat) (hw : Wall (F 0))
    (hc : ∀ m, m<n → ¬ Opens (F (4*m))) :
    ∀ m, m ≤ n → Wall (F (4*m)) := by
  intro m
  induction m with
  | zero => simpa using fun _ : 0 ≤ n => hw
  | succ m ih =>
    intro hm
    have h := (local_block _ (ih (by omega))).2.1 (hc m (by omega))
    have he : F (4*(m+1)) = drv clock (F (4*m)) 4 := by
      funext p
      rw [show 4*(m+1)=4*m+4 by omega, shift_block hf h0]
    rwa [he]

private theorem start3 {F : Nat → Nat → Bool} (hf : IsR30 F)
    (h0 : ∀ t, F t 0 = clock t) (q : Nat)
    (hr : ∀ p, p ≤ 7*q+7 → F 0 p = ref 0 p) :
    AgreeUpTo (fun p => F 3 (3+p)) (7*q+3) := by
  let A (t L : Nat) := ∀ p, p ≤ L → F t p = ref t p
  have shrink (t L : Nat) (h : A t (L+1)) : A (t+1) L := by
    intro p hp
    cases p with
    | zero => exact h0 _
    | succ p => rw [hf,ref_step,h _ (by omega),h _ (by omega),h _ (by omega)]
  have hold (t L : Nat) (h : A t (L+1)) (black : ref t (L+1) = true) : A (t+1) (L+1) := by
    intro p hp
    by_cases he : p = L+1
    · subst p
      rw [hf,ref_step,h L (by omega),h (L+1) (by omega),black]
      simp [rule]
    · exact shrink t L h p (by omega)
  have h1 : A 1 (7*q+7) :=
    hold 0 (7*q+6) hr (by
      have e : ref 0 (7*q+6+1) = ref 0 0 := ether_congr (by omega) rfl
      rw [e]; decide)
  have h2 : A 2 (7*q+6) := shrink 1 _ h1
  have h3 : A 3 (7*q+6) :=
    hold 2 (7*q+5) h2 (by
      have e : ref 2 (7*q+5+1) = ref 2 6 := ether_congr (by omega) rfl
      rw [e]; decide)
  intro p _ hp
  change F 3 (3+p) = e76 p 0
  rw [h3 (3+p) (by omega)]
  exact ether_congr (by omega) (by decide)

/-- With q+1 full ether rings initially, a first gate opening at tick 4n
    needs at least 8q+1 four-tick blocks, for every physical eastern completion. -/
theorem first_opening_lower_bound {F : Nat → Nat → Bool} (hf : IsR30 F)
    (h0 : ∀ t, F t 0 = clock t) (q n : Nat)
    (hr : ∀ p, p ≤ 7*q+7 → F 0 p = ref 0 p)
    (hclosed : ∀ m, m < n → ¬ Opens (F (4*m))) (hop : Opens (F (4*n))) :
    8*q+1 ≤ n := by
  by_cases hq : q = 0
  · subst q
    have hn : n ≠ 0 := by
      rintro rfl
      have h := hr 7 (by decide)
      have o := hop.1
      change F 0 7 = true at h
      change F 0 7 = false at o
      simp_all
    omega
  have hw : Wall (F 0) := by
    unfold Wall
    rw [hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), hr 4 (by omega),
        hr 5 (by omega), hr 6 (by omega)]
    decide
  have walls := wall_blocks hf h0 n hw hclosed
  let X := fun p => F 3 (3+p)
  have hdr (s : Nat) (hs : s ≤ 4*n) : F (3+s) 3 = wordAt w0001 s := by
    let m := (3+s)/4
    let a := (3+s)%4
    have hm : m ≤ n := by dsimp [m]; omega
    have ha : a < 4 := Nat.mod_lt _ (by decide)
    have ht : 3+s = 4*m+a := by dsimp [m,a]; omega
    rw [ht,shift_block hf h0,(local_block _ (walls m hm)).1 a ha]
    unfold wordAt
    congr 1
    omega
  have same : ∀ s, s ≤ 4*n → ∀ p, F (3+s) (3+p) = drv (wordAt w0001) X s p := by
    intro s
    induction s with
    | zero =>
      intro hs p
      cases p with
      | zero => simpa [drv] using hdr 0 hs
      | succ p => simp [drv,X]
    | succ s ih =>
      intro hs p
      cases p with
      | zero => simpa [drv_col0] using hdr (s+1) hs
      | succ p =>
        change F ((3+s)+1) ((3+p)+1) = _
        rw [hf]
        simp only [Nat.add_assoc,ih (by omega : s ≤ 4*n),drv]
  have observed : freeBit X n = true := by
    have h := (local_block _ (walls n (by omega))).2.2 hop
    rw [← shift_block hf h0 n 4 4] at h
    change drv (wordAt w0001) X (4*n+1) (0+1) = true
    rw [drv, ← same (4*n) (by omega) 0, ← same (4*n) (by omega) 1, ← same (4*n) (by omega) 2]
    change rule (F (3+4*n) 3) (F (3+4*n) 4) (F (3+4*n) 5) = true
    rw [← hf (3+4*n) 3, show 3+4*n+1 = 4*n+4 by omega]
    exact h
  have shield := (e76_b3_shielding_8q_plus_1 X q (by omega) (start3 hf h0 q hr)).2
  by_cases hn : n ≤ 8*q
  · have h := shield n hn
    rw [observed] at h
    contradiction
  · omega

/-! ### The first change on the unforced full line -/

/-- The same ether with sites indexed by all integers. -/
def refZ (t : Nat) (j : Int) : Bool := ether ((j+3)%7).toNat (1+t)

theorem refZ_nat (t p : Nat) : refZ t (p : Int) = ref t p := by
  apply ether_congr _ rfl
  omega

def FullRule (G : Nat → Int → Bool) : Prop :=
  ∀ t j, G (t+1) j = rule (G t (j-1)) (G t j) (G t (j+1))

private theorem refZ_step : FullRule refZ := by
  intro t j
  unfold refZ
  have h := ether_rule ((j+3)%7).toNat (1+t)
  rw [ether_congr (j := ((j+3)%7).toNat+6) (j' := ((j-1+3)%7).toNat) (by omega) rfl,
      ether_congr (j := ((j+3)%7).toNat+1) (j' := ((j+1+3)%7).toNat) (by omega) rfl] at h
  exact h

private theorem ref_phase (m a p : Nat) : ref (4*m+a) p = ref a p := by
  apply ether_congr rfl
  omega

/-- The active, white-tick neighbour in each intact block and in the opening block. -/
private theorem local_kicks (x : Nat → Bool) (hw : Wall x) :
    (drv clock x 1 1 = true ∧ drv clock x 3 1 = false) ∧
    (Opens x → drv clock x 5 1 = true ∧ drv clock x 7 1 = false ∧ drv clock x 9 1 = false) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hw
  constructor
  · simp [drv,clock,ref,rule,ether,etherTable,h1,h2,h3,h4]
  · rintro ⟨a,b⟩
    simp [drv,clock,ref,rule,ether,etherTable,h1,h2,h3,h4,h5,h6,a,b]

private theorem intact_kick {F : Nat → Nat → Bool} (hf : IsR30 F)
    (h0 : ∀ t, F t 0 = clock t) (m s : Nat) (hs : s < 4)
    (hw : Wall (F (4*m))) (hc : clock (4*m+s) = false) :
    F (4*m+s) 1 = ref (4*m+s) 1 := by
  rw [clock_phase] at hc
  rw [shift_block hf h0 m s 1, ref_phase]
  obtain ⟨h1,h3⟩ := (local_kicks _ hw).1
  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl
  · contradiction
  · exact h1
  · contradiction
  · exact h3

/-- The forced comparison east has precisely the full line's original eastern cells. -/
def driven (G : Nat → Int → Bool) := drv clock (fun p => G 0 p)

private theorem couple_until {G : Nat → Int → Bool} (hg : FullRule G)
    (hw : ∀ j, j ≤ 0 → G 0 j = refZ 0 j) (T : Nat)
    (heard : ∀ t, t < T → clock t = false → driven G t 1 = ref t 1) :
    ∀ t, t ≤ T →
      (∀ j, j ≤ 0 → G t j = refZ t j) ∧ (∀ p : Nat, G t p = driven G t p) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨hw, ?_⟩
    intro p
    cases p with
    | zero => exact (hw 0 (by decide)).trans (refZ_nat 0 0)
    | succ p => simp [driven,drv]
  | succ t ih =>
    intro ht
    obtain ⟨left,right⟩ := ih (by omega)
    have atZero : G (t+1) 0 = refZ (t+1) 0 := by
      rw [hg,refZ_step,left _ (by decide),left _ (by decide)]
      rw [show (0+1 : Int) = (1 : Nat) by decide, right 1,
          show refZ t 0 = clock t from refZ_nat t 0, refZ_nat t 1]
      cases h : clock t with
      | false => rw [heard t (by omega) h]
      | true => simp [rule]
    refine ⟨?_, ?_⟩
    · intro j hj
      by_cases he : j = 0
      · exact he ▸ atZero
      · rw [hg, refZ_step,left _ (by omega),left _ hj,left _ (by omega)]
    · intro p
      cases p with
      | zero =>
        exact atZero.trans (by rw [show refZ (t+1) 0 = clock (t+1) from refZ_nat _ 0]; rfl)
      | succ p =>
        rw [hg]
        rw [show ((p+1 : Nat):Int)-1 = (p:Int) by omega,
            show ((p+1 : Nat):Int)+1 = ((p+2 : Nat):Int) by omega,
            right p,right (p+1),right (p+2)]
        rfl

/-- If the driven gate first opens at block n, the ordinary, unforced full-line
    orbit first changes the centre at tick 4n+10. The whole western half
    agrees with the ether at every earlier tick. Only the bare wall is required. -/
theorem first_opening_centre_time {G : Nat → Int → Bool} (hg : FullRule G)
    (hw : ∀ j, j ≤ 0 → G 0 j = refZ 0 j) (wall : Wall (driven G 0)) (n : Nat)
    (hc : ∀ m, m < n → ¬ Opens (driven G (4*m))) (ho : Opens (driven G (4*n))) :
    (∀ t, t ≤ 4*n+9 → ∀ j, j ≤ 0 → G t j = refZ t j) ∧
    G (4*n+10) 0 ≠ refZ (4*n+10) 0 := by
  let F := driven G
  have hf : IsR30 F := drv_isR30 _ _
  have h0 : ∀ t, F t 0 = clock t := drv_col0 _ _
  have walls := wall_blocks hf h0 n wall hc
  obtain ⟨⟨h1,h3⟩, late⟩ := local_kicks _ (walls n (by omega))
  obtain ⟨h5,h7,h9⟩ := late ho
  have heard (t : Nat) (ht : t < 4*n+9) (black : clock t = false) : driven G t 1 = ref t 1 := by
    by_cases he : t < 4*n
    · let m := t/4
      let s := t%4
      have ha : t = 4*m+s := by dsimp [m,s]; omega
      rw [ha] at black ⊢
      exact intact_kick hf h0 m s (Nat.mod_lt _ (by decide)) (walls m (by dsimp [m]; omega)) black
    · let s := t-4*n
      have ha : t = 4*n+s := by dsimp [s]; omega
      rw [ha,clock_phase] at black
      change F t 1 = _
      rw [ha,shift_block hf h0 n s 1,ref_phase]
      have hs : s ≤ 8 := by dsimp [s]; omega
      rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 by omega)
        with h|h|h|h|h|h|h|h|h <;> rw [h] at black ⊢
      · exact absurd black (by decide)
      · exact h1
      · exact absurd black (by decide)
      · exact h3
      · exact absurd black (by decide)
      · exact h5
      · exact absurd black (by decide)
      · exact h7
      · exact absurd black (by decide)
  have both := couple_until hg hw (4*n+9) heard
  refine ⟨fun t ht => (both t ht).1, ?_⟩
  obtain ⟨left,right⟩ := both (4*n+9) (by omega)
  have mismatch : F (4*n+9) 1 = false := by
    rw [shift_block hf h0 n 9 1]; exact h9
  have center : refZ (4*n+9) 0 = false := (refZ_nat _ 0).trans (ref_phase n 9 0)
  have east : refZ (4*n+9) ((1:Nat):Int) = true := (refZ_nat _ 1).trans (ref_phase n 9 1)
  change G ((4*n+9)+1) 0 ≠ refZ ((4*n+9)+1) 0
  rw [hg,refZ_step,left _ (by decide),left _ (by decide),
    show (0+1 : Int) = (1:Nat) by decide,right 1, center,east]
  change rule _ false (F (4*n+9) 1) ≠ rule _ false true
  rw [mismatch]
  cases refZ (4*n+9) (0-1) <;> decide

/-- If the gate never opens beside the bare wall, the full line keeps its
    western ether at every tick. -/
theorem no_opening_west {G : Nat → Int → Bool} (hg : FullRule G)
    (hw : ∀ j : Int, j ≤ 0 → G 0 j = refZ 0 j) (wall : Wall (driven G 0))
    (no : ∀ n, ¬ Opens (driven G (4*n))) :
    ∀ t j, j ≤ 0 → G t j = refZ t j := by
  let F := driven G
  have hf : IsR30 F := drv_isR30 _ _
  have h0 : ∀ t, F t 0 = clock t := drv_col0 _ _
  have heard (t : Nat) (white : clock t = false) : driven G t 1 = ref t 1 := by
    let m := t/4
    let s := t%4
    have ha : t = 4*m+s := by dsimp [m,s]; omega
    have w := wall_blocks hf h0 m wall (fun i _ => no i) m (by omega)
    rw [ha] at white ⊢
    exact intact_kick hf h0 m s (Nat.mod_lt _ (by decide)) w white
  intro t
  exact (couple_until hg hw t (fun u _ => heard u) t (by omega)).1

/-- If the centre follows its ether clock through T then its physical east
    agrees with the driven half-line at every tick through T. -/
theorem east_agrees_through {G : Nat → Int → Bool} (hg : FullRule G) (T : Nat)
    (hc : ∀ t, t ≤ T → G t 0 = refZ t 0) :
    ∀ t, t ≤ T → ∀ p : Nat, G t p = driven G t p := by
  intro t
  induction t with
  | zero =>
    intro h p
    cases p with
    | zero => exact (hc _ h).trans (refZ_nat _ 0)
    | succ p => simp [driven,drv]
  | succ t ih =>
    intro h p
    cases p with
    | zero => exact (hc _ h).trans (refZ_nat _ 0)
    | succ p =>
      rw [hg,show ((p+1 : Nat):Int)-1 = (p:Int) by omega,
          show ((p+1 : Nat):Int)+1 = ((p+2 : Nat):Int) by omega,
          ih (by omega) p,ih (by omega) (p+1),ih (by omega) (p+2)]
      rfl

/-- An arbitrary ordinary Rule 30 orbit initially equal to the ether at all
    sites j ≤ 7(q+1) keeps its whole western half through tick 32q+13.
    In ring notation, the first possible change is at tick 32k−18. -/
theorem full_line_shield {G : Nat → Int → Bool} (hg : FullRule G)
    (q : Nat) (hr : ∀ j : Int, j ≤ ((7*q+7 : Nat) : Int) → G 0 j = refZ 0 j) :
    ∀ t, t < 32*q+14 → ∀ j : Int, j ≤ 0 → G t j = refZ t j := by
  let F := driven G
  have hf : IsR30 F := drv_isR30 _ _
  have h0 : ∀ t, F t 0 = clock t := drv_col0 _ _
  have hw : ∀ j : Int, j ≤ 0 → G 0 j = refZ 0 j := fun j hj => hr j (by omega)
  have initial : ∀ p : Nat, p ≤ 7*q+7 → F 0 p = ref 0 p := by
    intro p hp
    cases p with
    | zero => rfl
    | succ p =>
      change G 0 (p+1 : Nat) = ref 0 (p+1)
      exact (hr _ (by omega)).trans (refZ_nat _ _)
  have wall : Wall (F 0) := by
    unfold Wall
    rw [initial 1 (by omega),initial 2 (by omega),initial 3 (by omega),
        initial 4 (by omega),initial 5 (by omega),initial 6 (by omega)]
    decide
  by_cases h : ∃ m, Opens (F (4*m))
  · obtain ⟨n,ho,hc⟩ := Rule30DrivenLeft.exists_least_nat h
    have hn := first_opening_lower_bound hf h0 q n initial hc ho
    have he := (first_opening_centre_time hg hw wall n hc ho).1
    exact fun t ht => he t (by omega)
  · exact fun t _ => no_opening_west hg hw wall (fun m ho => h ⟨m,ho⟩) t

end EtherGateShield

import EtherGateShield
import RelayDelay

/-! Iterating a certified two-ring delay in an ordinary full-line Rule 30 orbit. -/
namespace RelayShield

open EtherGateShield
open Ruliology.CellularAutomata
open Rule30Ether

/-- A restarted east with the first opening two rings out may have any sites
    beyond 22. Its next inner gate stays shut for the first 19 blocks. -/
def PairDelay : Prop :=
  ∀ x : Nat → Bool, (∀ p, 1 ≤ p → p ≤ 20 → x p = ref 0 p) →
    x 21 = false → x 22 = false → ∀ m, m < 19 → ¬ Opens (drv clock x (4*m))

/-- Every full line starting with k rings to the observer's east and pure
    ether to its west keeps that whole western half through tick T−1. -/
def Shield (k T : Nat) : Prop :=
  ∀ G : Nat → Int → Bool, FullRule G →
    (∀ j : Int, j ≤ ((7*k : Nat):Int) → G 0 j = refZ 0 j) →
    ∀ t, t < T → ∀ j : Int, j ≤ 0 → G t j = refZ t j

private theorem ref_space (t : Nat) (j : Int) : refZ t (j+14) = refZ t j := by
  apply ether_congr _ rfl
  omega

private theorem ref_time (n s : Nat) (j : Int) : refZ (4*n+s) j = refZ s j := by
  apply ether_congr rfl
  omega

private theorem bare_wall {G : Nat → Int → Bool}
    (h : ∀ p : Nat, 1 ≤ p → p ≤ 6 → G 0 p = ref 0 p) : Wall (driven G 0) := by
  change G 0 (1:Nat) = false ∧ G 0 (2:Nat) = false ∧ G 0 (3:Nat) = false ∧
    G 0 (4:Nat) = false ∧ G 0 (5:Nat) = true ∧ G 0 (6:Nat) = true
  rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
      h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide)]
  decide

private theorem wall_values {x : Nat → Bool} (h : Wall x) (p : Nat) (h1 : 1 ≤ p) (h6 : p ≤ 6) :
    x p = ref 0 p := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  rcases (show p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

private theorem restarted_shield (delay : PairDelay) {G : Nat → Int → Bool} (hg : FullRule G)
    (hwest : ∀ j : Int, j ≤ 20 → G 0 j = refZ 0 j) (a : G 0 21 = false) (b : G 0 22 = false) :
    ∀ t, t < 86 → ∀ j : Int, j ≤ 0 → G t j = refZ t j := by
  have hi (p : Nat) (_ : 1 ≤ p) (hp : p ≤ 20) : G 0 p = ref 0 p :=
    (hwest _ (by omega)).trans (refZ_nat _ _)
  have west := fun j (hj : j ≤ (0:Int)) => hwest j (by omega)
  have wall := bare_wall (fun p h1 h6 => hi p h1 (by omega))
  by_cases ex : ∃ m, Opens (driven G (4*m))
  · obtain ⟨n,ho,hc⟩ := Rule30DrivenLeft.exists_least_nat ex
    have hn : 19 ≤ n := by
      by_cases h : n < 19
      · exact False.elim (delay (fun p => G 0 p) hi a b n h ho)
      · omega
    have he := (first_opening_centre_time hg west wall n hc ho).1
    exact fun t ht => he t (by omega)
  · exact fun t _ => no_opening_west hg west wall (fun m ho => ex ⟨m,ho⟩) t

/-- Moving the observer two rings west adds 76 protected ticks. At the first
    outer opening the *actual* row already contains the six intact sites and
    the two white gate cells, so restarting there needs no independence assumption. -/
theorem add_two_rings (delay : PairDelay) (k T : Nat) (hk : 1 ≤ k) (h : Shield k T) :
    Shield (k+2) (T+76) := by
  intro G hg initial
  let E := fun t (j : Int) => G t (j+14)
  have he : FullRule E := by
    intro t j
    dsimp [E]
    rw [hg]
    congr 2 <;> omega
  have ei (j : Int) (hj : j ≤ ((7*k : Nat):Int)) : E 0 j = refZ 0 j :=
    (initial (j+14) (by omega)).trans (ref_space _ _)
  have ew (j : Int) (hj : j ≤ 0) : E 0 j = refZ 0 j := ei j (by omega)
  have wall : Wall (driven E 0) :=
    bare_wall (fun p _ hp => (ei _ (by omega)).trans (refZ_nat _ _))
  intro t ht j hj
  have old (s : Nat) (y : Int) (hy : E s (y-14) = refZ s (y-14)) :
      G s y = refZ s y := by
    have e := ref_space s (y-14)
    dsimp [E] at hy
    rw [show y-14+14=y by omega] at e hy
    exact hy.trans e.symm
  by_cases ex : ∃ m, Opens (driven E (4*m))
  · obtain ⟨n,ho,hc⟩ := Rule30DrivenLeft.exists_least_nat ex
    obtain ⟨bw,breaks⟩ := first_opening_centre_time he ew wall n hc ho
    have hn : T ≤ 4*n+10 := by
      by_cases before : 4*n+10 < T
      · exact False.elim (breaks (h E he ei _ before 0 (by decide)))
      · omega
    by_cases prior : t < 4*n
    · exact old t j (bw _ (by omega) _ (by omega))
    let H := fun s (y : Int) => G (4*n+s) y
    have hH : FullRule H := fun s y => hg (4*n+s) y
    have compare := east_agrees_through he (4*n) (fun s hs => bw s (by omega) 0 (by decide))
    have real (p : Nat) : G (4*n) ((p:Int)+14) = driven E (4*n) p := compare _ (by omega) p
    have six : Wall (driven E (4*n)) :=
      wall_blocks (drv_isR30 clock (fun p => E 0 p)) (drv_col0 _ _) n wall hc n (by omega)
    have base (y : Int) (hy : y ≤ 20) : H 0 y = refZ 0 y := by
      by_cases left : y ≤ 14
      · exact (old _ y (bw (4*n) (by omega) _ (by omega))).trans (ref_time n 0 y)
      · let p := (y-14).toNat
        have p1 : 1 ≤ p := by dsimp [p]; omega
        have p6 : p ≤ 6 := by dsimp [p]; omega
        have eq : (p:Int)+14 = y := by dsimp [p]; omega
        change G (4*n) y = refZ 0 y
        rw [← eq,real,wall_values six p p1 p6,ref_space,refZ_nat]
    have white (p : Nat) (hp : driven E (4*n) p = false) :
        H 0 ((p:Int)+14) = false := (real p).trans hp
    have a : H 0 21 = false := white 7 ho.1
    have b : H 0 22 = false := white 8 ho.2
    let s := t-4*n
    have shift : 4*n+s = t := by dsimp [s]; omega
    have hs : s < 86 := by dsimp [s]; omega
    have safe := restarted_shield delay hH base a b s hs j hj
    change G (4*n+s) j = refZ s j at safe
    rw [← shift]
    exact safe.trans (ref_time n s j).symm
  · exact old t j (no_opening_west he ew wall (fun m ho => ex ⟨m,ho⟩) t _ (by omega))

theorem odd_rings (delay : PairDelay) (m : Nat) : Shield (2*m+1) (76*m+14) := by
  induction m with
  | zero => exact fun G hg hi => full_line_shield hg 0 hi
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,show 76*(m+1)+14 = (76*m+14)+76 by omega]
    exact add_two_rings delay _ _ (by omega) ih

theorem even_rings (delay : PairDelay) (m : Nat) : Shield (2*m+2) (76*m+46) := by
  induction m with
  | zero => exact fun G hg hi => full_line_shield hg 1 hi
  | succ m ih =>
    rw [show 2*(m+1)+2 = (2*m+2)+2 by omega,show 76*(m+1)+46 = (76*m+46)+76 by omega]
    exact add_two_rings delay _ _ (by omega) ih

/-- The unforced, all-completions bound with the finite certificate discharged. -/
theorem odd_full_line_shield (m : Nat) : Shield (2*m+1) (76*m+14) :=
  odd_rings RelayDelay.two_relay_closed m

/-- The even-ring base preserves the extra 32 ticks in the two-ring kit bound. -/
theorem even_full_line_shield (m : Nat) : Shield (2*m+2) (76*m+46) :=
  even_rings RelayDelay.two_relay_closed m

end RelayShield

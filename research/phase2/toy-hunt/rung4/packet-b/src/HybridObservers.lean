import LeftmostWindow
import TailNinety
import Ruliology.CellularAutomata.Rule30FiniteConfigs

namespace DrivenWindow
open Carpet (History West Window)
open Ruliology.CellularAutomata.Rule30Jen (rule EventuallyPeriodic)

/-- Rule 90 acts at each strictly eastern site. -/
def East90 (h : History) : Prop :=
  ∀ t i : Nat, h (t+1) (↑(i+1)) = xor (h t (↑i)) (h t (↑(i+2)))

/-- In either half, the western boundary of a nonempty left-finite row
moves one site west per tick. This includes a seed entirely east of zero. -/
private theorem advance_leftmost {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z) (t : Nat) : LeftmostAt h t (z-t) := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have shift (i : Int) (hi : i < z-t) : h (t+1) i = h t (i+1) := by
      by_cases bound : i ≤ 0
      · rw [west t i bound, ih.2 _ (by omega), ih.2 i hi]
        simp [rule]
      · let j := (i-1).toNat
        have atSite : (↑(j+1):Int) = i := by dsimp [j]; omega
        have atLeft : (j:Int) = i-1 := by dsimp [j]; omega
        have atRight : (↑(j+2):Int) = i+1 := by dsimp [j]; omega
        have eq := east t j
        rw [atSite, atLeft, atRight, ih.2 _ (by omega)] at eq
        simpa using eq
    constructor
    · rw [shift _ (by omega), show z-((t+1:Nat):Int)+1=z-t by omega]
      exact ih.1
    · intro i hi
      rw [shift i (by omega)]
      exact ih.2 _ (by omega)

/-- A near-doubling common period is impossible for the centre and its
neighbour starting from any row with a leftmost black site, on either side. -/
theorem hybrid_leftmost_margin {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z) (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 0 a b p → Window h 1 a b p → b+M < 2*a := by
  let T := z.toNat
  let d := (-z).toNat
  have atEdge := advance_leftmost west east start T
  rw [show z-(T:Int) = -(d:Int) by dsimp [T,d]; omega] at atEdge
  refine ⟨T+WindowLog.deadline p (M+d),?_⟩
  intro a b old hc he
  have bound := restarted_masked_window_at west atEdge hp old hc (fun t lo hi => by
    rw [hc t lo hi, he t lo hi])
  omega

/-- A periodic pair to the east propagates back through the linear region,
losing one tick at the endpoint per site crossed. -/
theorem east_pair_at_interface {h : History} (east : East90 h) (j : Nat) {a b p : Nat}
    (c : Window h (j:Int) a b p) (e : Window h (↑(j+1)) a b p) :
    Window h 0 a (b-j) p ∧ Window h 1 a (b-j) p := by
  induction j generalizing b with
  | zero => simpa using And.intro c e
  | succ j ih =>
    have parent (t : Nat) : h t (j:Int) = xor (h (t+1) (↑(j+1))) (h t (↑(j+2))) := by
      rw [east t j]; simp
    have left : Window h (j:Int) a (b-1) p := by
      intro t lo hi
      rw [parent (t+p), parent t, show t+p+1=(t+1)+p by omega,
        c (t+1) (by omega) (by omega), e t lo (by omega)]
    have both := ih left (fun t lo hi => c t lo (by omega))
    simpa only [show b-1-j=b-(j+1) by omega] using both

/-- With Rule 30 to the west and Rule 90 to the east, the interface
and every column east of it are aperiodic. Initially there need only be
a leftmost black cell and an eventually spatially periodic eastern tail. -/
theorem hybrid_eastern_columns_aperiodic {h : History} (west : West h) (east : East90 h)
    {z : Int} (start : LeftmostAt h 0 z)
    (tail : EventuallyPeriodic (fun i : Nat => h 0 (i:Int))) (j : Nat) :
    ¬ EventuallyPeriodic (fun t => h t (j:Int)) := by
  let f : History := fun t i => h t ((j:Int)+i)
  have law : TailNinety.EastStep (fun t i : Nat => f t (i:Int)) := by
    intro t i
    simpa [f,Nat.add_assoc,Int.add_assoc] using east t (j+i)
  have shifted : EventuallyPeriodic (fun i : Nat => f 0 (i:Int)) := by
    obtain ⟨T,p,hp,rep⟩ := tail
    refine ⟨T,p,hp,fun i hi => ?_⟩
    simpa [f,Nat.add_assoc,Int.add_assoc] using rep (j+i) (by omega)
  intro per
  obtain ⟨p,M,hp,quiet⟩ := TailNinety.periodic_tail_windows law shifted (by simpa [f] using per)
  obtain ⟨N,bound⟩ := hybrid_leftmost_margin west east start p (M+j) hp
  obtain ⟨a,b,old,long,c,e⟩ := quiet N
  obtain ⟨here,next⟩ := east_pair_at_interface east j
    (by simpa [TailNinety.Window,Window,f] using c)
    (by simpa [TailNinety.Window,Window,f] using e)
  have short := bound a (b-j) old here next
  omega

/-- Every nonzero finite seed is included, even when it starts wholly
east of the interface. Here FinConfig is the official kit predicate. -/
theorem finite_hybrid_eastern_columns_aperiodic {h : History}
    (west : West h) (east : East90 h)
    (finite : Ruliology.CellularAutomata.Rule30PeriodTwoSideways.FinConfig (h 0))
    (nonzero : ∃ i, h 0 i = true) (j : Nat) :
    ¬ EventuallyPeriodic (fun t => h t (j:Int)) := by
  obtain ⟨z,black,white⟩ := Ruliology.CellularAutomata.Rule30FiniteConfigs.exists_leftmost finite nonzero
  apply hybrid_eastern_columns_aperiodic west east (z:=z) ⟨black,white⟩ _ j
  obtain ⟨W,bound⟩ := finite
  refine ⟨W+1,1,by decide,?_⟩
  intro i hi
  exact (bound ((i+1:Nat):Int) (by omega)).trans (bound (i:Int) (by omega)).symm

end DrivenWindow

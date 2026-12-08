import CornerOrder
import CornerDeficit
import CornerGates
import EastCorner
import PhysicalEntropy

/-! A cube reordered at its two easternmost coordinates. Each winning
assignment of its remaining 2L physical bits contributes one triple to
the true physical word deficit. -/
namespace CornerPhysical
open CubeBoundary (Row Table Fibre total sumx tab rot write)
open CornerDeficit (triples)
open PhysicalEntropy (label row)

def high (x : Row) (i : Nat) := x (i+2)
def pack (lo hi : Row) (i : Nat) := if i<2 then lo i else hi (i-2)

private theorem recover (u : Row) : pack u (high u)=u := by
  funext i
  by_cases h : i<2 <;> simp [pack,high,h,show ¬i<2 → i-2+2=i by omega]

private theorem write_high (u : Row) (k : Nat) (b : Bool) :
    high (write u (k+2) b)=write (high u) k b := by
  funext i; simp [write,high]

private theorem erase_write (x u : Row) (k : Nat) (b : Bool) :
    pack (write x (k+2) b) u=pack x u := by
  funext i
  by_cases h : i<2
  · simp [pack,h,write,show i≠k+2 by omega]
  · simp [pack,h]

/-- Sum the size-three face indicators over the 2^m outer assignments. -/
theorem triples_split (m : Nat) (x : Row) (f : Row → Nat) (i : Nat) :
    triples ((tab (m+2) x f).fibre i) =
      sumx m (high x) (fun u => triples ((tab 2 (pack x u) f).fibre i)) := by
  induction m generalizing x with
  | zero => simp [sumx,recover]
  | succ m ih =>
    change triples ((tab (m+2) (write x (m+2) false) f).fibre i) +
      triples ((tab (m+2) (write x (m+2) true) f).fibre i) = _
    simp only [ih,write_high,erase_write,sumx]

def N (L : Nat) := 2*L+2
def W (L : Nat) := 4^(L+1)
def observe (L : Nat) (u : Row) := label L (rot (N L) 2 u)
def zero : Row := fun _ => false

private def chosen (u : Row) (a b : Bool) := write (write (pack zero u) 1 b) 0 a

/-- A two-bit assignment in the innermost branches is precisely the
literal physical corner, with the outer assignment on its other sites. -/
private theorem lift_corner (n : Nat) (u : Row) (a b : Bool) :
    row (n+2) (rot (N (n+2)) 2 (chosen u a b)) =
      EastCorner.corner n (row (n+2) u) a b := by
  let L := n+2
  let m := 2*L
  have nN : N (n+2)=m+2 := rfl
  funext p
  by_cases edgeA : p=(n:Int)+1
  · subst p
    have inside : -((n+2:Nat):Int)-1 ≤ (n:Int)+1 ∧ (n:Int)+1 ≤ (n+2:Nat) := by omega
    have idx : ((n:Int)+1+(n+2:Nat)+1).toNat=m := by dsimp [m,L]; omega
    simp only [row,ite_eq_left inside,idx,EastCorner.corner,nN,rot,ite_eq_left (by omega : m<m+2),Nat.mod_self,chosen,write,ite_true]
  · by_cases edgeB : p=(n:Int)+2
    · subst p
      have inside : -((n+2:Nat):Int)-1 ≤ (n:Int)+2 ∧ (n:Int)+2 ≤ (n+2:Nat) := by omega
      have idx : ((n:Int)+2+(n+2:Nat)+1).toNat=m+1 := by dsimp [m,L]; omega
      have res : (m+1+2)%(m+2)=1 := by
        rw [show m+1+2=1+(m+2) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      simp only [row,ite_eq_left inside,idx,EastCorner.corner,ite_eq_right edgeA,nN,rot,ite_eq_left (by omega : m+1<m+2),res,chosen,write,ite_eq_right (by decide : (1:Nat)≠0),ite_true]
    · by_cases inside : -((n+2:Nat):Int)-1 ≤ p ∧ p ≤ (n+2:Nat)
      · let k := (p+(n+2:Nat)+1).toNat
        have small : k<m := by dsimp [k,m,L]; omega
        simp only [EastCorner.corner,ite_eq_right edgeA,ite_eq_right edgeB,row,ite_eq_left inside]
        change rot (m+2) 2 (chosen u a b) k=u k
        simp [rot,show k<m+2 by omega,Nat.mod_eq_of_lt (by omega : k+2<m+2),
          chosen,write,pack,show k+2≠1 by omega,show ¬k+2<2 by omega]
      · simp only [EastCorner.corner,ite_eq_right edgeA,ite_eq_right edgeB,row,ite_eq_right inside]

theorem event_has_triple (n : Nat) (u : Row) (event : CornerGates.Event (n+2) (row (n+2) u)) :
    ∃ i<W (n+2), ((tab 2 (pack zero u) (observe (n+2))).fibre i).mass=3 := by
  let L := n+2
  let f := observe L
  let i := f (chosen u true true)
  have black : row L u n=true := by
    simpa only [show ((n+2:Nat):Int)-2=n by omega] using event.1
  have gates (s : Nat) (hs : s<n+1) :
      Ruliology.CellularAutomata.Rule30Realization.evol (row L u) (s+1) ((n:Int)-s)=false := by
    have h := event.2 (s+1) (by omega) (by omega)
    rwa [show ((n+2:Nat):Int)-1-(s+1:Nat)=(n:Int)-s by omega] at h
  have tag (a b : Bool) : f (chosen u a b)=i ↔ (a||b)=true := by
    change label L (rot (N L) 2 (chosen u a b)) = label L (rot (N L) 2 (chosen u true true)) ↔ _
    rw [PhysicalEntropy.label_eq,lift_corner,lift_corner]
    exact EastCorner.split black gates a b true true
  refine ⟨i,PhysicalEntropy.encode_lt ..,?_⟩
  have no : f (chosen u false false)≠i := fun h => by simpa using (tag false false).1 h
  have y1 := (tag true false).2 rfl
  have y2 := (tag false true).2 rfl
  have y3 := (tag true true).2 rfl
  change ((decide (f (chosen u false false)=i)).toNat + (decide (f (chosen u true false)=i)).toNat) +
    ((decide (f (chosen u false true)=i)).toNat + (decide (f (chosen u true true)=i)).toNat) = 3
  simp [no,y1,y2,y3]

private theorem total_member (k : Nat) (f : Nat → Nat) (i : Nat) (hi : i<k) : f i≤total k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases eq : i=k
    · subst i; omega
    · have := ih (by omega); omega

private theorem exchange (n k : Nat) (x : Row) (f : Row → Nat → Nat) :
    sumx n x (fun u => total k (f u)) = total k (fun i => sumx n x (fun u => f u i)) := by
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    change sumx n x (fun u => total k (f u)+f u k) = _
    rw [CubeBoundary.sumx_add,ih]; rfl

noncomputable def won (L : Nat) (u : Row) : Nat := by
  classical
  exact if CornerGates.Event L (row L u) then 1 else 0

/-- A literal bound on the physical table's total number of size-three
fibres, one per successful assignment outside the two easternmost sites. -/
theorem events_le_triples (L : Nat) (hL : 2≤L) :
    sumx (2*L) zero (won L) ≤
      total (W L) (fun i => triples ((tab (N L) zero (observe L)).fibre i)) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, L=n+2 := ⟨L-2,by omega⟩
  let L := n+2
  let G := fun (u : Row) i => triples ((tab 2 (pack zero u) (observe L)).fibre i)
  have sing (u : Row) : won L u≤total (W L) (G u) := by
    by_cases good : CornerGates.Event L (row L u)
    · obtain ⟨i,hi,tri⟩ := event_has_triple n u good
      have h := total_member (W L) (G u) i hi
      change (decide (((tab 2 (pack zero u) (observe L)).fibre i).mass=3)).toNat ≤ _ at h
      change ((tab 2 (pack zero u) (observe L)).fibre i).mass=3 at tri
      rw [decide_eq_true tri] at h
      simpa only [won,ite_eq_left good,Bool.toNat_true] using h
    · simp [won,good]
  have lower := CubeBoundary.sumx_le (2*L) zero sing
  rw [exchange] at lower
  exact Nat.le_trans lower (Nat.le_of_eq (congrArg (total (W L)) (funext (fun i => (triples_split (2*L) zero (observe L) i).symm))))

end CornerPhysical

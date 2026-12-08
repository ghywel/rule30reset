import FlipRecord
import CubeTable

/-! Physical adjacent-pair entropy and the historical westward reach of a
single flipped bit, both on the same finite fair background cube. -/
namespace PhysicalEntropy

open FlipRecord (pairWord flip shifted reached)
open CubeBoundary (total flipBit write sumx tab factors)
open Ruliology.CellularAutomata.Rule30Realization (evol)

abbrev Bits := Nat → Bool
def coordinate (L j : Nat) : Int := (j:Int) - L - 1

/-- The 2L+2 bits of the physical cone occupy sites −L−1 through L. -/
def row (L : Nat) (u : Bits) (q : Int) : Bool :=
  if -(L:Int)-1 ≤ q ∧ q ≤ (L:Int) then u (q+L+1).toNat else false

theorem row_switch (L j : Nat) (hi : j<2*L+2) (u : Bits) :
    row L (flipBit u j) = flip (row L u) (coordinate L j) := by
  funext q
  by_cases inside : -(L:Int)-1 ≤ q ∧ q ≤ (L:Int)
  · by_cases hit : q = coordinate L j
    · have index : (q+L+1).toNat = j := by dsimp [coordinate] at hit; omega
      rw [FlipRecord.flip, ite_eq_left hit]
      simp [row,inside,flipBit,write,index]
    · have index : (q+L+1).toNat ≠ j := by dsimp [coordinate] at hit; omega
      simp only [FlipRecord.flip,ite_eq_right hit,row,ite_eq_left inside,flipBit,write,ite_eq_right index]
  · have miss : q ≠ coordinate L j := by dsimp [coordinate]; omega
    simp only [FlipRecord.flip,ite_eq_right miss,row,ite_eq_right inside]

def digit (p : Bool × Bool) := p.1.toNat + 2*p.2.toNat
private theorem digit_lt (p : Bool × Bool) : digit p < 4 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide
private theorem digit_inj (p q : Bool × Bool) (h : digit p = digit q) : p=q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨a',b'⟩ := q
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [digit]

def encode : Nat → (Nat → Bool × Bool) → Nat
  | 0,_ => 0
  | n+1,f => 4*encode n f + digit (f n)

theorem encode_lt (n : Nat) (f : Nat → Bool × Bool) : encode n f < 4^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => have := digit_lt (f n); rw [encode,Nat.pow_succ]; omega

theorem encode_eq (n : Nat) (f g : Nat → Bool × Bool) :
    encode n f = encode n g ↔ ∀ i < n, f i = g i := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    constructor
    · intro eq i hi
      have hf := digit_lt (f n)
      have hg := digit_lt (g n)
      change 4*encode n f + digit (f n) = 4*encode n g + digit (g n) at eq
      by_cases last : i=n
      · subst i; exact digit_inj (f n) (g n) (by omega)
      · exact ih.mp (by omega) i (by omega)
    · intro words
      rw [encode,encode,(ih.2 (fun j hj => words j (by omega))),words n (by omega)]

def label (L : Nat) (u : Bits) :=
  encode (L+1) (fun t => (evol (row L u) t (-1), evol (row L u) t 0))

theorem label_eq (L : Nat) (u v : Bits) :
    label L u = label L v ↔ pairWord (row L u) L = pairWord (row L v) L := by
  rw [label,label,encode_eq]
  constructor
  · intro equal; funext t; exact equal t.val t.isLt
  · intro equal i hi; exact congrFun equal ⟨i,hi⟩

noncomputable def hit (L : Nat) (u : Bits) (j : Nat) : Nat := by
  classical
  exact (decide (reached (shifted (row L u) (j+1:Nat)) L (j+1))).toNat

theorem west_pivot (L : Nat) (u : Bits) (i : Nat) (h : i<L+2) :
    label L (flipBit u i) ≠ label L u := by
  intro eq
  have eq' := (label_eq ..).1 eq
  rw [row_switch _ _ (by omega)] at eq'
  exact FlipRecord.western_pivotal _ _ _ (by dsimp [coordinate]; omega)
    (by dsimp [coordinate]; omega) eq'

theorem east_pivot (L : Nat) (u : Bits) (j : Nat) (h : j<L) :
    (decide (label L (flipBit u (L+2+j)) ≠ label L u)).toNat = hit L u j := by
  classical
  unfold hit
  have pos : coordinate L (L+2+j) = ((j+1:Nat):Int) := by dsimp [coordinate]; omega
  have iff : label L (flipBit u (L+2+j)) ≠ label L u ↔
      reached (shifted (row L u) (j+1:Nat)) L (j+1) := by
    apply (not_congr (label_eq L (flipBit u (L+2+j)) u)).trans
    rw [row_switch _ _ (by omega),pos]
    exact FlipRecord.eastern_pivotal_iff _ _ _ (by omega)
  apply congrArg Bool.toNat
  by_cases yes : label L (flipBit u (L+2+j)) ≠ label L u
  · exact (decide_eq_true yes).trans (decide_eq_true (iff.mp yes)).symm
  · exact (decide_eq_false yes).trans (decide_eq_false (fun h => yes (iff.mpr h))).symm

private theorem total_split (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun j => f (a+j)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    change total (a+b) f + f (a+b) = total a f + (total b (fun j => f (a+j)) + f (a+b))
    rw [ih,Nat.add_assoc]

private theorem total_congr (a : Nat) (f g : Nat → Nat) (h : ∀ j<a, f j = g j) :
    total a f = total a g := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [total,h a (by omega),ih (fun i hi => h i (by omega))]

private theorem total_ones (a : Nat) : total a (fun _ => 1) = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [total,ih]

/-- On each fixed full input, the pivotal tally equals L+2 compulsory
western pivots plus the translated single-flip historical reach indicators. -/
theorem pivotal_total (L : Nat) (u : Bits) :
    total (2*L+2) (fun j => (decide (label L (flipBit u j) ≠ label L u)).toNat) =
      L+2+total L (hit L u) := by
  rw [show 2*L+2 = (L+2)+L by omega,total_split]
  have west := total_congr (L+2) (fun j => (decide (label L (flipBit u j) ≠ label L u)).toNat)
    (fun _ => 1) (fun j hj => by simp [west_pivot L u j hj])
  rw [west,total_ones]
  exact congrArg (L+2+·) (total_congr _ _ _ (east_pivot L u))

/-- Integer form of H(pair word) ≤ L+2 + expected historical eastern pivotal
count. Each fair cube row carries all 2L+2 seed bits. At site j the term is
the event that a single flip on the shifted background reached −j by age L. -/
theorem entropy_reach (L : Nat) :
    let n := 2*L+2
    let x : Bits := fun _ => false
    let T := tab n x (label L)
    2^(n*2^n) ≤
      2^(2^n*(L+2) + sumx n x (fun u => total L (hit L u))) *
      factors (4^(L+1)) (fun i => (T.fibre i).mass ^ (T.fibre i).mass) := by
  dsimp only
  let n := 2*L+2
  let x : Bits := fun _ => false
  have bound := CubeBoundary.Table.entropy_influence (tab n x (label L)) (4^(L+1))
    (CubeBoundary.tab_covered n x (label L) _ (fun _ => encode_lt ..))
  rw [CubeBoundary.changes_tab,
      CubeBoundary.sumx_congr n x (fun u => pivotal_total L u),
      CubeBoundary.sumx_add n x (fun _ => L+2) (fun u => total L (hit L u)),
      CubeBoundary.sumx_const] at bound
  exact bound

end PhysicalEntropy

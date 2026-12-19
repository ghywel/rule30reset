module

public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Two binary reports on five adjacent sites

On X,A,B,C,Y record X and Y XOR (if A then C else B). In arbitrary Rule 30
histories equal reports through 14 dates force agreement on the whole strip
at date 13, counting from zero. 13 dates do not suffice to determine their
last row. R250–R252, using a decreasing rank on pairs as in MirrorPairs.

The certificate uses six-bit rows A..F (two cells beyond Y), fresh X common
to both histories, and unrestricted incoming cells at the eastern edge.
Each hex digit is zero for a resolved or incompatible pair, otherwise the
longest remaining ambiguous path including the current pair. make_rank.py
generates the data. The kernel independently checks a sufficient inequality.
-/
@[expose] public section
namespace TensorAge.StripFour
open Ruliology.CellularAutomata
open Rule30Jen (rule cell)
open Rule30Realization (evol evol_seed seed)
open Rule30FiniteMaskedJen (window_jen_col orCol)

def report (a b c y : Bool) := xor y (if a then c else b)

structure Row where
  a : Bool
  b : Bool
  c : Bool
  y : Bool
  e : Bool
  f : Bool

private def step (u : Row) (x g : Bool) : Row :=
  ⟨rule x u.a u.b, rule u.a u.b u.c, rule u.b u.c u.y, rule u.c u.y u.e,
    rule u.y u.e u.f, rule u.e u.f g⟩

private def key (u : Row) : Nat := u.a.toNat + 2*u.b.toNat + 4*u.c.toNat +
  8*u.y.toNat + 16*u.e.toNat + 32*u.f.toNat

private def obs (u : Row) := report u.a u.b u.c u.y
private def same (u v : Row) := u.a == v.a && u.b == v.b && u.c == v.c

set_option maxRecDepth 4000
set_option maxHeartbeats 0

private def table : Nat → Nat
  | 0 => 0xb980020000019020b7600200000a60a0b9800200000190203a600200000b8090
  | 1 => 0x2110010000026002211001000002100921100100000260027110010000021009
  | 2 => 0x0003a01b1380000000039014c24000000003a01b138000000005c014a2500000
  | 3 => 0xc11008000003006261100600000d0016c1100800000300622110060000060018
  | 4 => 0xc2600500000020515250050000002075c260050000002051272005000000602b
  | 5 => 0x0005508172000c00000b506171000600000b508172000c00000270c151000500
  | 6 => 0x0003202b4080020000032027201002000003202b408002000004202720100200
  | 7 => 0x0003101203400100000310120250050000031012034001000004101202500a00
  | 8 => 0x0004202031a0020000042020291002000004202031a002000003202027100400
  | 9 => 0x00011002433001000001100212d0010000011002433001000001100212c00100
  | 10 => 0x3160000000041013316000000004501231600000000410134150000000056012
  | 11 => 0x000300121370010000030012126006000003001213700100000a001212700c00
  | 12 => 0x000040161520010000004013a420030000004016152001000000a01344200500
  | 13 => 0x2100080000021058210005000002101521000800000210587100050000021016
  | 14 => 0x701001000005201230100100000510137010010000052012201001000007101a
  | 15 => 0x0720040000017041062004000002702407200400000170410270040000022073
  | 16 => 0x1220030000062030122003000001802012200300000620301280030000012020
  | 17 => 0x3160010000041003316001000004500231600100000410034150010000056002
  | 18 => 0x00011012433000000001101212d0000000011012433000000001101212c00000
  | 19 => 0x2410010000020012261001000002002326100100000200127210010000020069
  | 20 => 0x1230040000002046123004000000205112300400000020461520040000003021
  | 21 => 0x0009406371000300000640377500080000094067710003000002703a48000800
  | 22 => 0x0002308120100300000230313020040000023081201003000005303130200300
  | 23 => 0x0001105902700400000110430470010000011059027004000001104304700100
  | 24 => 0x000520209170020000052020291002000005202091700200000620202b100b00
  | 25 => 0x0001100258600100000110021270010000011002586001000001100212800100
  | 26 => 0x3180000000041013317000000004801231800000000410134180000000058012
  | 27 => 0x0003001213400100000300121250050000030012134001000004001212500a00
  | 28 => 0x0000301512900100000030143340050000003015129001000000301433b00300
  | 29 => 0xc10008000003106261000600000d1016c1000800000310622100060000061018
  | 30 => 0x2010010000026012201001000002101920100100000260127010010000021019
  | 31 => 0x02c003000001203102b00300000c207302c003000001203107200300000cc02b
  | 32 => 0x3360020000013020395002000004503039600200000130204350020000056090
  | 33 => 0x711001000005200231100100000510037110010000052002211001000007100a
  | 34 => 0x0005501214800000000550126230000000055012148000000003601252600000
  | 35 => 0x2110080000020058211005000002001521100800000200587110050000020016
  | 36 => 0xc2d004000000204142d0040000002054c2d0040000002041252004000000d02a
  | 37 => 0x0004503172000d0000045071610003000004507172000d00000260d151000400
  | 38 => 0x0003202940500200000320282010020000032029405002000004202920100200
  | 39 => 0x000310120370010000031012026006000003101203700100000a101202700c00
  | 40 => 0x0004202031700200000420202810020000042020317002000003202027100400
  | 41 => 0x0001100243300100000110021270010000011002433001000001100212600100
  | 42 => 0x3160000000041013316000000004501231600000000410134150000000056012
  | 43 => 0x0003001213400100000300121250050000030012134001000004001212500900
  | 44 => 0x0000301512600100000030143340050000003015126001000000301433b00300
  | 45 => 0xb10007000003106251000600000d1015b1000700000310622100060000051016
  | 46 => 0x2010010000026012201001000002101920100100000260126010010000021017
  | 47 => 0x026003000001203102500300000420330260030000012031032003000005602b
  | 48 => 0x1220030000062030122003000001802012200300000620301280030000012020
  | 49 => 0x3160010000041003316001000004500231600100000410034150010000056002
  | 50 => 0x00011012433000000001101212d0000000011012433000000001101212c00000
  | 51 => 0x2410010000020012261001000002002326100100000200127210010000020069
  | 52 => 0x1230040000002046123004000000205112300400000020461520040000003021
  | 53 => 0x0009406371000300000640377500080000094067710003000002703a48000800
  | 54 => 0x0002308120100300000230313020040000023081201003000005303130200300
  | 55 => 0x0001105902700400000110430470010000011059027004000001104304700100
  | 56 => 0x000520209130020000052020291002000005202091300200000620202b100b00
  | 57 => 0x0001100258600100000110021230010000011002586001000001100212800100
  | 58 => 0x3180000000041013317000000004801231800000000410134180000000058012
  | 59 => 0x0003001213400100000300121250050000030012134001000004001212500a00
  | 60 => 0x0000301512900100000030143340050000003015129001000000301433500300
  | 61 => 0xc10008000003106261000600000d1016c1000800000310622100060000061018
  | 62 => 0x2010010000024012201001000002101320100100000240127010010000021019
  | 63 => 0x02c003000001203102b00300000c207302c003000001203107200300000cc02b
  | _ => 0

private def rank (u v : Row) : Nat := (table (key u) >>> (4*key v)) % 16

private def valid (u v : Row) : Bool :=
  if obs u == obs v then
    if same u v then rank u v == 0
    else decide (0 < rank u v ∧ rank u v ≤ 13 ∧
      ∀ x g h : Bool, rank (step u x g) (step v x h) < rank u v)
  else rank u v == 0

private def fromBits (i : Nat) : Row :=
  ⟨i.testBit 0, i.testBit 1, i.testBit 2, i.testBit 3, i.testBit 4, i.testBit 5⟩

private theorem verified : ∀ i j : Fin 64, valid (fromBits i.val) (fromBits j.val) = true := by
  decide +kernel

private theorem check (u v : Row) : valid u v = true := by
  have key_ok : ∀ a b c y e f : Bool, key ⟨a,b,c,y,e,f⟩ < 64 ∧
      fromBits (key ⟨a,b,c,y,e,f⟩) = ⟨a,b,c,y,e,f⟩ := by
    intro a b c y e f
    cases a <;> cases b <;> cases c <;> cases y <;> cases e <;> cases f <;> exact ⟨by decide,rfl⟩
  have ok (z : Row) : key z < 64 ∧ fromBits (key z) = z := key_ok _ _ _ _ _ _
  have h := verified ⟨_, (ok u).1⟩ ⟨_, (ok v).1⟩
  change valid (fromBits (key u)) (fromBits (key v)) = true at h
  rwa [(ok u).2,(ok v).2] at h

private theorem small (u v : Row) : rank u v ≤ 13 := by
  have ok := check u v
  unfold valid at ok
  split at ok
  · split at ok
    · simp only [beq_iff_eq] at ok
      omega
    · exact (of_decide_eq_true ok).2.1
  · simp only [beq_iff_eq] at ok
    omega

private theorem force (u v : Row) (e : obs u = obs v) (h : rank u v = 0) :
    u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.y = v.y := by
  have ok := check u v
  have eq : same u v = true := by
    apply Classical.byContradiction
    intro ne
    simp only [valid, e, beq_self_eq_true, ↓reduceIte, ne] at ok
    exact absurd (of_decide_eq_true ok).1 (by omega)
  simp [same] at eq
  obtain ⟨⟨ha,hb⟩,hc⟩ := eq
  refine ⟨ha,hb,hc,?_⟩
  unfold obs report at e
  rw [ha,hb,hc] at e
  simpa using e

private theorem shrink (u v : Row) (x g f : Bool) (e : obs u = obs v) :
    rank (step u x g) (step v x f) ≤ rank u v - 1 := by
  have ok := check u v
  unfold valid at ok
  rw [ite_eq_left (beq_iff_eq.mpr e)] at ok
  split at ok
  · have eq := force _ _ e (beq_iff_eq.mp ok)
    have nx := check (step u x g) (step v x f)
    have a : same (step u x g) (step v x f) = true := by
      simp [same,step,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
    unfold valid at nx
    rw [ite_eq_left a] at nx
    split at nx <;> simp only [beq_iff_eq] at nx <;> omega
  · have := (of_decide_eq_true ok).2.2 x g f
    omega

def strip (u : Int → Bool) (t : Nat) (i : Int) : Row :=
  ⟨evol u t (i+1),evol u t (i+2),evol u t (i+3),evol u t (i+4),evol u t (i+5),evol u t (i+6)⟩

private theorem evolve (u : Int → Bool) (t : Nat) (i : Int) :
    strip u (t+1) i = step (strip u t i) (evol u t i) (evol u t (i+7)) := by
  unfold strip step
  simp only [evol]
  congr 2 <;> congr 1 <;> try omega

def reading (u : Int → Bool) (t : Nat) (i : Int) :=
  report (evol u t (i+1)) (evol u t (i+2)) (evol u t (i+3)) (evol u t (i+4))

def Agree (u v : Int → Bool) (a b : Nat) (i : Int) (n : Nat) :=
  ∀ s < n, evol u (a+s) i = evol v (b+s) i ∧ reading u (a+s) i = reading v (b+s) i

theorem recover {u v : Int → Bool} {a b n : Nat} {i : Int}
    (h : Agree u v a b i n) (s : Nat) (hs : 13 ≤ s) (he : s < n) :
    evol u (a+s) (i+1) = evol v (b+s) (i+1) ∧
    evol u (a+s) (i+2) = evol v (b+s) (i+2) ∧
    evol u (a+s) (i+3) = evol v (b+s) (i+3) ∧
    evol u (a+s) (i+4) = evol v (b+s) (i+4) := by
  have bound (r : Nat) (hr : r ≤ n) :
      rank (strip u (a+r) i) (strip v (b+r) i) ≤ 13-r := by
    induction r with
    | zero => exact small _ _
    | succ r ih =>
      have eq := h r hr
      rw [Nat.add_succ, Nat.add_succ, evolve, evolve, eq.1]
      exact Nat.le_trans (shrink _ _ _ _ _ eq.2) (Nat.sub_le_sub_right (ih (by omega)) _)
  exact force (strip u (a+s) i) (strip v (b+s) i) (h s he).2 (by
    have := bound s (by omega)
    omega)

theorem impossible {u : Int → Bool} {lo i : Int}
    (edge : u lo = true) (exterior : ∀ p, p < lo → u p = false)
    {a b n : Nat} (hab : a < b) (inside : lo - (b : Int) - 13 ≤ i)
    (long : i - lo + b + 26 < n) (h : Agree u u a b i n) : False := by
  let m := (i - lo + b + 13).toNat
  have hm : i - (m : Int) = lo - ((b+13 : Nat) : Int) := by unfold m; omega
  have room : m+13 < n := by unfold m; omega
  refine window_jen_col (i:=i) (t₁:=a+13) (t₂:=b+13) edge exterior m (by omega) hm ?_ ?_
  · intro s hs
    rw [Nat.add_assoc,Nat.add_assoc b]
    exact (h (13+s) (by omega)).1
  · intro s hs
    unfold orCol
    rw [Nat.add_assoc, Nat.add_assoc b, (h (13+s) (by omega)).1,
      (recover h (13+s) (by omega) (by omega)).1]

theorem age {a b N i : Nat} (ha : a < N) (hb : b < N)
    (obsEq : Agree seed seed a b i (N+i+26)) : a = b := by
  have edge : seed 0 = true := by decide
  have exterior : ∀ p, p < 0 → seed p = false := by
    intro p hp
    simp [seed, show p ≠ 0 by omega]
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro lt
    exact impossible (i:=i) (n:=N+i+26) edge exterior lt (by omega) (by omega)
      (fun s hs => ⟨(obsEq s hs).1.symm,(obsEq s hs).2.symm⟩)
  · apply Nat.le_of_not_gt
    intro lt
    exact impossible (i:=i) (n:=N+i+26) edge exterior lt (by omega) (by omega) obsEq

/-- A full-lattice witness with both rows supported in [-12,16]. -/
private def exampleRow (n : Nat) (j : Int) : Bool :=
  decide (-12 ≤ j ∧ j ≤ 16) && n.testBit (j+12).toNat

theorem sharp : ∃ u v, Agree u v 0 0 0 13 ∧
    ¬(evol u 12 1 = evol v 12 1 ∧ evol u 12 2 = evol v 12 2 ∧ evol u 12 3 = evol v 12 3) ∧
    ∀ j, j < -12 ∨ 16 < j → u j = false ∧ v j = false := by
  refine ⟨exampleRow 20821603, exampleRow 50108402, ?_, by decide +kernel, ?_⟩
  · have hh : ∀ i : Fin 13,
        evol (exampleRow 20821603) i.val 0 = evol (exampleRow 50108402) i.val 0 ∧
        reading (exampleRow 20821603) i.val 0 = reading (exampleRow 50108402) i.val 0 := by
      decide +kernel
    intro s hs
    rw [Nat.zero_add]
    exact hh ⟨s,hs⟩
  · intro j hj
    simp [exampleRow, show ¬ (-12 ≤ j ∧ j ≤ 16) by omega]

end TensorAge.StripFour

import PairFibre
import PhysicalEntropy

/-! A bijection from physical collisions to pairs of independent eastern
words driven by an independent temporal word, plus two unused fair bits. -/
namespace DrivenCollision

open Ruliology.CellularAutomata.Rule30Realization (evol rh)
open FlipRecord (pairWord)
abbrev Word (k : Nat) := Fin k → Bool
abbrev Seed (L : Nat) := Word (2*L+2)

def extend {k : Nat} (u : Word k) (i : Nat) :=
  if h : i<k then u ⟨i,h⟩ else false

def background {L : Nat} (u : Seed L) := PhysicalEntropy.row L (extend u)

def readSeed (L : Nat) (x : Int → Bool) (i : Fin (2*L+2)) :=
  x (PhysicalEntropy.coordinate L i.val)

def east {L : Nat} (u : Seed L) (i : Fin L) := background u (i.val+1:Nat)

def right {L : Nat} (e : Word L) (q : Int) :=
  if h : 1≤q ∧ q≤(L:Int) then e ⟨(q-1).toNat,by omega⟩ else false

def clock {L : Nat} (c : Word L) (last : Bool) (t : Nat) :=
  if h : t<L then c ⟨t,h⟩ else last

def masked {L : Nat} (c e : Word L) (t : Fin L) :=
  c t || rh (right e) (extend c) t.val 1

def Agrees (L : Nat) (c e f : Word L) := masked c e = masked c f

theorem background_read {L : Nat} (u : Seed L) : readSeed L (background u) = u := by
  funext i
  have lo : -(L:Int)-1 ≤ PhysicalEntropy.coordinate L i := by unfold PhysicalEntropy.coordinate; omega
  have hi : PhysicalEntropy.coordinate L i ≤ (L:Int) := by unfold PhysicalEntropy.coordinate; omega
  have loc : (PhysicalEntropy.coordinate L i + L + 1).toNat = i.val := by
    unfold PhysicalEntropy.coordinate; omega
  simp [readSeed,background,PhysicalEntropy.row,lo,hi,loc,extend,i.isLt]

theorem read_background (L : Nat) (x : Int → Bool)
    (far : ∀ q, q < -(L:Int)-1 ∨ (L:Int)<q → x q=false) :
    background (readSeed L x) = x := by
  funext q
  by_cases inside : -(L:Int)-1 ≤ q ∧ q ≤ (L:Int)
  · have h : (q+L+1).toNat < 2*L+2 := by omega
    have inv : PhysicalEntropy.coordinate L (q+L+1).toNat = q := by
      unfold PhysicalEntropy.coordinate; omega
    simp [background,PhysicalEntropy.row,inside,extend,h,readSeed,inv]
  · simp only [background,PhysicalEntropy.row,ite_eq_right inside,far q (by omega)]

theorem outside_east {L : Nat} (u : Seed L) : PairFibre.outside L (right (east u)) (background u) := by
  intro q free
  by_cases here : 1≤q ∧ q≤(L:Int)
  · simp [right,here,east]
    congr 1
    omega
  · have off : ¬(-(L:Int)-1 ≤ q ∧ q ≤ L) := by omega
    simp only [background,PhysicalEntropy.row,ite_eq_right off,right,dite_eq_right here]

structure Chart (L : Nat) where
  drive : Word L
  eastern : Word L
  lastCentre : Bool
  lastWest : Bool

private theorem chart_ext {L} {a b : Chart L} (d : a.drive=b.drive) (e : a.eastern=b.eastern)
    (c : a.lastCentre=b.lastCentre) (w : a.lastWest=b.lastWest) : a=b := by
  cases a; cases b; simp_all

def describe {L : Nat} (u : Seed L) : Chart L :=
  ⟨fun i => evol (background u) i.val 0, east u, evol (background u) L 0, evol (background u) L (-1)⟩

def Fits {L : Nat} (u : Seed L) (a : Chart L) :=
  PairFibre.skeleton L (right a.eastern) (clock a.drive a.lastCentre) a.lastWest (background u)

theorem fits_of_describe {L : Nat} (u : Seed L) : Fits u (describe u) := by
  refine ⟨outside_east u,?_,rfl⟩
  intro t ht
  by_cases h : t<L
  · simp [describe,clock,h]
  · have := show t=L by omega
    simp [describe,clock,this]

theorem describe_of_fits {L : Nat} {u : Seed L} {a : Chart L} (h : Fits u a) : describe u=a := by
  have drive (i : Fin L) : evol (background u) i.val 0 = a.drive i := by
    simpa [clock,i.isLt] using h.2.1 i.val (by omega)
  have e (i : Fin L) : east u i = a.eastern i := by
    unfold east
    rw [h.1 _ (Or.inr (by omega))]
    have yes : 1 ≤ ((i.val+1:Nat):Int) ∧ ((i.val+1:Nat):Int) ≤ L := by omega
    unfold right
    rw [dite_eq_left yes]
    congr 1
    apply Fin.ext
    simp
  have last : evol (background u) L 0 = a.lastCentre := by simpa [clock] using h.2.1 L (by omega)
  exact chart_ext (funext drive) (funext e) last h.2.2

noncomputable def restore {L : Nat} (a : Chart L) : Seed L :=
  readSeed L (Classical.choose (PairFibre.unique_skeleton L (right a.eastern)
    (clock a.drive a.lastCentre) a.lastWest))

theorem restore_fits {L : Nat} (a : Chart L) : Fits (restore a) a := by
  let ex := PairFibre.unique_skeleton L (right a.eastern) (clock a.drive a.lastCentre) a.lastWest
  have h := (Classical.choose_spec ex).1
  have far (q : Int) (hq : q < -(L:Int)-1 ∨ (L:Int)<q) : Classical.choose ex q = false := by
    rw [h.1 q (by omega)]
    simp [right,show ¬(1≤q ∧ q≤(L:Int)) by omega]
  change PairFibre.skeleton _ _ _ _ (background (readSeed L (Classical.choose ex)))
  rwa [read_background _ _ far]

theorem describe_restore {L : Nat} (a : Chart L) : describe (restore a)=a :=
  describe_of_fits (restore_fits a)

theorem restore_describe {L : Nat} (u : Seed L) : restore (describe u)=u := by
  let a := describe u
  obtain ⟨x,_,uniq⟩ := PairFibre.unique_skeleton L (right a.eastern) (clock a.drive a.lastCentre) a.lastWest
  have eq := (uniq _ (restore_fits a)).trans (uniq _ (fits_of_describe u)).symm
  have := congrArg (readSeed L) eq
  simpa only [background_read] using this

private theorem prefix_rh (r : Int → Bool) (a b : Nat → Bool) (t : Nat)
    (same : ∀ i<t, a i=b i) (p : Int) : rh r a t p = rh r b t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp only [rh,same t (by omega),ih (fun i hi => same i (by omega))]

theorem chart_west {L : Nat} (a : Chart L) (u : Seed L) (hu : Fits u a) (t : Fin L) :
    evol (background u) t.val (-1) =
      xor (clock a.drive a.lastCentre (t.val+1)) (masked a.drive a.eastern t) := by
  rw [PairFibre.skeleton_west L _ _ _ _ hu t.val t.isLt]
  have same (i : Nat) (hi : i<t.val) : clock a.drive a.lastCentre i = extend a.drive i := by
    have := show i<L by omega
    simp [clock,extend,this]
  rw [prefix_rh _ _ _ t.val same]
  simp [masked,clock,t.isLt]

theorem pair_eq_iff {L : Nat} (u v : Seed L) :
    pairWord (background u) L = pairWord (background v) L ↔
    (describe u).drive = (describe v).drive ∧ (describe u).lastCentre = (describe v).lastCentre ∧
    (describe u).lastWest = (describe v).lastWest ∧
    Agrees L (describe u).drive (east u) (east v) := by
  have hu := fits_of_describe u
  have hv := fits_of_describe v
  constructor
  · intro eq
    have c (i : Nat) (hi : i≤L) : evol (background u) i 0 = evol (background v) i 0 :=
      congrArg Prod.snd (congrFun eq ⟨i, by omega⟩)
    have w (i : Nat) (hi : i≤L) : evol (background u) i (-1) = evol (background v) i (-1) :=
      congrArg Prod.fst (congrFun eq ⟨i, by omega⟩)
    have same : (describe u).drive = (describe v).drive := funext (fun i => c i (by omega))
    have last : (describe u).lastCentre = (describe v).lastCentre := c L (by omega)
    refine ⟨same,last,w L (by omega),funext (fun t => ?_)⟩
    have step := w t.val (by omega)
    rw [chart_west _ _ hu t,chart_west _ _ hv t,same,last] at step
    rw [same]
    exact Bool.xor_right_inj.mp step
  · rintro ⟨same,last,lastW,agree⟩
    funext i
    apply Prod.ext
    · by_cases old : i.val<L
      · change evol (background u) i.val (-1) = evol (background v) i.val (-1)
        rw [chart_west _ _ hu ⟨i.val,old⟩,chart_west _ _ hv ⟨i.val,old⟩,←same,←last]
        exact congrArg (xor _) (congrFun agree ⟨i.val,old⟩)
      · change evol (background u) i.val (-1) = evol (background v) i.val (-1)
        rw [show i.val=L by omega]
        exact lastW
    · by_cases old : i.val<L
      · exact congrFun same ⟨i.val,old⟩
      · change evol (background u) i.val 0 = evol (background v) i.val 0
        rw [show i.val=L by omega]
        exact last

abbrev Pairs (L : Nat) := {z : Seed L × Seed L //
  pairWord (background z.1) L = pairWord (background z.2) L}

abbrev Triples (L : Nat) := {z : Word L × Word L × Word L // Agrees L z.1 z.2.1 z.2.2}

def pack {L : Nat} (p : Pairs L) : (Bool × Bool) × Triples L :=
  ⟨⟨(describe p.val.1).lastCentre,(describe p.val.1).lastWest⟩,
   ⟨⟨(describe p.val.1).drive,east p.val.1,east p.val.2⟩,((pair_eq_iff _ _).mp p.property).2.2.2⟩⟩

private theorem east_restore {L : Nat} (a : Chart L) : east (restore a)=a.eastern :=
  congrArg Chart.eastern (describe_restore a)

noncomputable def unpack {L : Nat} (y : (Bool × Bool) × Triples L) : Pairs L := by
  let a : Chart L := ⟨y.2.val.1,y.2.val.2.1,y.1.1,y.1.2⟩
  let b : Chart L := ⟨y.2.val.1,y.2.val.2.2,y.1.1,y.1.2⟩
  refine ⟨⟨restore a,restore b⟩,(pair_eq_iff _ _).mpr ?_⟩
  rw [describe_restore,describe_restore,east_restore,east_restore]
  exact ⟨rfl,rfl,rfl,y.2.property⟩

theorem pack_unpack {L : Nat} (y : (Bool × Bool) × Triples L) : pack (unpack y) = y := by
  apply Prod.ext
  · simp only [pack,unpack,describe_restore]
  · apply Subtype.ext
    simp only [pack,unpack,describe_restore,east_restore]

theorem unpack_pack {L : Nat} (p : Pairs L) : unpack (pack p) = p := by
  obtain ⟨⟨u,v⟩,h⟩ := p
  obtain ⟨d,c,w,_⟩ := (pair_eq_iff u v).mp h
  apply Subtype.ext
  apply Prod.ext
  · exact restore_describe u
  · change restore ⟨(describe u).drive,east v,(describe u).lastCentre,(describe u).lastWest⟩ = v
    rw [d,c,w]
    exact restore_describe v

end DrivenCollision

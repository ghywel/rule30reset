import Ruliology.CellularAutomata.Rule30StripCertificates
import Ruliology.CellularAutomata.Rule30Prize

namespace TriangleFour

open Ruliology.CellularAutomata.Rule30StripCertificates

/-- The west cell and its eastern neighbour when the west cell is white. -/
def mask (s : Nat) : Nat := if s.testBit 0 then 1 else if s.testBit 1 then 2 else 0

/-- A perfect-hash lookup only accelerates the certificate. Equality with the
full stored word is checked at every lookup. The class number is a topological
rank decreasing on every edge that changes class. -/
structure Layer where
  width : Nat
  buckets : Nat
  count : Nat
  shifts : Nat
  nodes : Nat
  classes : Nat
  deriving Inhabited

def field (bits value index : Nat) := (value >>> (bits*index)) % (2^bits)

def Layer.index (d : Layer) (s : Nat) : Nat :=
  let n := max 1 d.buckets
  (s/n + field 12 d.shifts (s%n)) % (max 1 d.count)
def key (n : Nat) := n % 131072
def Layer.raw (d : Layer) (s : Nat) := field 36 d.nodes (d.index s)
def Layer.rank (d : Layer) (s : Nat) := (d.raw s / 131072) % 2048
def Layer.phase (d : Layer) (s : Nat) := d.raw s / 268435456
def Layer.spec (d : Layer) (r : Nat) := field 80 d.classes r
def Layer.per (d : Layer) (s : Nat) := d.spec (d.rank s) % 64
def Layer.digit (d : Layer) (s : Nat) :=
  ((d.spec (d.rank s) / 64) >>> (2*d.phase s)) % 4
def Layer.valid (d : Layer) (s : Nat) : Bool := s != 0 && key (d.raw s) == s
def Layer.keep (d : Layer) (s : Nat) : Bool := d.valid s && d.per s == 0
def Layer.allows (d : Layer) (P : Nat → Bool) : Bool :=
  (List.range (max 1 d.count)).all fun i =>
    let s := key (field 36 d.nodes i)
    !d.valid s || P s

theorem checked_row {d : Layer} {P : Nat → Bool} (ok : d.allows P=true)
    {s : Nat} (v : d.valid s=true) : P s=true := by
  have hi : d.index s < max 1 d.count := Nat.mod_lt _ (by omega)
  have e := List.all_eq_true.mp ok (d.index s) (List.mem_range.mpr hi)
  have same : key (d.raw s)=s := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp v).2
  change (!d.valid (key (d.raw s)) || P (key (d.raw s))) = true at e
  simpa [same,v] using e

def Layer.edge (d : Layer) (s v : Nat) : Bool :=
  !d.valid v || (decide (d.rank v ≤ d.rank s) &&
    (d.rank v != d.rank s || d.per s == 0 ||
      d.phase v == (d.phase s + 1) % d.per s))

def Layer.graphOK (d : Layer) : Bool :=
  d.allows fun s =>
    (d.per s == 0 || (decide (d.phase s < d.per s) && mask s == d.digit s)) &&
    [false,true].all fun a => [false,true].all fun b =>
      d.edge s (stripStep d.width a b s)

def overlay (d e : Layer) : Bool :=
  d.allows fun s => !d.keep s || [0,1].all fun b =>
    let u := 2*s+b
    !d.keep (u % 2^d.width) || e.valid u

private theorem overlay_sound {d e : Layer} (ok : overlay d e=true)
    (u : Nat) (high : d.keep (u/2)=true) (low : d.keep (u%2^d.width)=true) :
    e.valid u=true := by
  have node := checked_row ok (Bool.and_eq_true_iff.mp high).1
  simp only [high,Bool.not_true,Bool.false_or] at node
  have m : u%2 ∈ ([0,1]:List Nat) := by simp; omega
  have step := List.all_eq_true.mp node _ m
  have split : 2*(u/2)+u%2=u := by omega
  simpa [split,low] using step

theorem settle (d : Layer) (ok : d.graphOK=true) (f : Nat → Nat)
    (steps : ∀ t,∃ a b : Bool,f (t+1) = stripStep d.width a b (f t))
    (avoid : ∀ T P,0<P → (∀ t,T≤t → mask (f (t+P))=mask (f t)) → False)
    (valid : ∃ T,∀ t,T≤t → d.valid (f t)=true) :
    ∃ T,∀ t,T≤t → d.keep (f t)=true := by
  obtain ⟨T,hT⟩ := valid
  have trans (t : Nat) (lo : T≤t) : d.rank (f (t+1))≤d.rank (f t) ∧
      (d.rank (f (t+1))=d.rank (f t) → 0<d.per (f t) →
        d.phase (f (t+1))=(d.phase (f t)+1)%d.per (f t)) := by
    obtain ⟨a,b,ab⟩ := steps t
    have aa : a ∈ [false,true] := by cases a <;> simp
    have bb : b ∈ [false,true] := by cases b <;> simp
    have n := checked_row ok (hT t lo)
    have e := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp n).2 a aa) b bb
    rw [←ab] at e
    simp only [Layer.edge,hT (t+1) (by omega),Bool.not_true,Bool.false_or,Bool.and_eq_true,
      decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at e
    exact ⟨e.1, fun eq pos => by rcases e.2 with (h|h)|h <;> omega⟩
  obtain ⟨U,hU,stable⟩ := antitone_eventually_const (fun t=>d.rank (f t)) T (fun t ht=>(trans t ht).1)
  have per_eq (t : Nat) (ht : U≤t) : d.per (f t)=d.per (f U) := by
    simp only [Layer.per,stable t ht]
  by_cases zero : d.per (f U)=0
  · exact ⟨U,fun t ht=>by simp [Layer.keep,hT t (by omega),per_eq t ht,zero]⟩
  · let P := d.per (f U)
    have pos : 0<P := Nat.pos_of_ne_zero zero
    have readAt (t : Nat) (ht : U≤t) : d.phase (f t)<P ∧ mask (f t)=
        ((d.spec (d.rank (f U))/64) >>> (2*d.phase (f t)))%4 := by
      have e := (Bool.and_eq_true_iff.mp (checked_row ok (hT t (by omega)))).1
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,per_eq t ht] at e
      rcases e with h|h
      · contradiction
      · simpa only [Layer.digit,stable t ht] using h
    exfalso
    apply avoid U P pos
    intro t ht
    have step (k : Nat) : d.phase (f (t+k))=(d.phase (f t)+k)%P := by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt (readAt t ht).1]
      | succ k ih =>
        have eq : d.rank (f (t+k+1))=d.rank (f (t+k)) :=
          (stable _ (by omega)).trans (stable _ (by omega)).symm
        have ps := per_eq (t+k) (by omega)
        have inc := (trans (t+k) (by omega)).2 eq (by omega)
        rw [ps,ih] at inc
        change d.phase (f (t+k+1))=((d.phase (f t)+k)%P+1)%P at inc
        simpa only [Nat.mod_add_mod,Nat.add_assoc] using inc
    have atP := step P
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (readAt t ht).1] at atP
    rw [(readAt (t+P) (by omega)).2,(readAt t ht).2,atP]

abbrev Rows := Nat → Nat → Nat → Nat

def Good (d : Layer) (row : Rows) : Prop :=
  ∀ j,d.width+j≤17 → ∃ T,∀ t,T≤t → d.keep (row d.width j t)=true

def Evolves (row : Rows) : Prop := ∀ w j t,4≤w → w+j≤17 →
  ∃ a b : Bool,row w j (t+1)=stripStep w a b (row w j t)
def Splits (row : Rows) : Prop := ∀ w j t,4≤w → (w+1)+j≤17 →
  row (w+1) j t / 2 = row w (j+1) t ∧ row (w+1) j t % 2^w = row w j t
def Nonperiodic (row : Rows) : Prop := ∀ w j,4≤w → w+j≤17 →
  ∀ T P,0<P → (∀ t,T≤t → mask (row w j (t+P))=mask (row w j t)) → False

theorem carry (d e : Layer) (valid : overlay d e=true) (ok : e.graphOK=true)
    (adj : e.width=d.width+1) (lb : 4≤d.width) (row : Rows)
    (steps : Evolves row) (split : Splits row) (jen : Nonperiodic row)
    (prev : Good d row) : Good e row := by
  intro j hj
  apply settle e ok (row e.width j) (fun t=>steps _ _ t (by omega) hj) (jen _ _ (by omega) hj)
  obtain ⟨A,hA⟩ := prev j (by omega)
  obtain ⟨B,hB⟩ := prev (j+1) (by omega)
  refine ⟨max A B,fun t ht=>?_⟩
  have eq := split d.width j t lb (by omega)
  rw [←adj] at eq
  apply overlay_sound valid
  · rw [eq.1]; exact hB t (by omega)
  · rw [eq.2]; exact hA t (by omega)

end TriangleFour

import FourLogic

namespace TriangleProduct
open Ruliology.CellularAutomata.Rule30StripCertificates
open TriangleFour (field mask Rows)

def pack (a b : Nat) := a + 512*b
def first (s : Nat) := s % 512
def second (s : Nat) := s / 512
theorem unpack1 (a b : Nat) (h : a<512) : first (pack a b)=a := by unfold first pack; omega
theorem unpack2 (a b : Nat) (h : a<512) : second (pack a b)=b := by unfold second pack; omega
def ob (s k layer : Nat) := mask ((if layer=0 then first s else second s) >>> k)

structure Layer where
  width : Nat
  buckets : Nat
  count : Nat
  shifts : Nat
  nodes : Nat
  classes : Nat
  deriving Inhabited

def Layer.index (d : Layer) (s : Nat) :=
  let n := max 1 d.buckets
  (s/n + field 12 d.shifts (s%n)) % max 1 d.count
def Layer.raw (d : Layer) (s : Nat) := field 40 d.nodes (d.index s)
def key (r : Nat) := r%524288
def Layer.valid (d : Layer) (s : Nat) : Bool := key (d.raw s) == s+1
def Layer.rank (d : Layer) (s : Nat) := (d.raw s / 524288)%2048
def Layer.phase (d : Layer) (s : Nat) := d.raw s / 1073741824
def Layer.spec (d : Layer) (r : Nat) := field 48 d.classes r
def Layer.per (d : Layer) (s : Nat) := d.spec (d.rank s)%64
def Layer.site (d : Layer) (s : Nat) := (d.spec (d.rank s)/64)%16
def Layer.side (d : Layer) (s : Nat) := (d.spec (d.rank s)/1024)%2
def Layer.digit (d : Layer) (s : Nat) :=
  ((d.spec (d.rank s)/2048) >>> (2*d.phase s))%4
def Layer.keep (d : Layer) (s : Nat) : Bool := d.valid s && d.per s == 0
def Layer.allows (d : Layer) (P : Nat → Bool) : Bool :=
  (List.range (max 1 d.count)).all fun i =>
    let s := key (field 40 d.nodes i)-1
    !d.valid s || P s

theorem checked {d : Layer} {P : Nat → Bool} (ok : d.allows P=true)
    {s : Nat} (v : d.valid s=true) : P s=true := by
  have hi : d.index s < max 1 d.count := Nat.mod_lt _ (by omega)
  have e := List.all_eq_true.mp ok (d.index s) (List.mem_range.mpr hi)
  have same : key (d.raw s)=s+1 := beq_iff_eq.mp v
  change (!d.valid (key (d.raw s)-1) || P (key (d.raw s)-1)) = true at e
  simpa [same,v] using e

def Layer.node (d : Layer) (s : Nat) : Bool :=
  d.per s == 0 || (decide (d.site s+1<d.width) &&
    (if d.per s=63 then ob s (d.site s) 0 == ob s (d.site s) 1
     else decide (d.phase s<d.per s) && ob s (d.site s) (d.side s) == d.digit s))
def Layer.edge (d : Layer) (s v : Nat) : Bool :=
  !d.valid v || (decide (d.rank v≤d.rank s) &&
    (d.rank v != d.rank s || d.per s == 0 || d.per s == 63 ||
      d.phase v == (d.phase s+1)%d.per s))
def Layer.graphOK (d : Layer) : Bool := d.allows fun s => d.node s &&
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c => [false,true].all fun e =>
    d.edge s (pack (stripStep d.width a b (first s)) (stripStep d.width c e (second s)))
def extend (s b c : Nat) := pack (2*first s+b) (2*second s+c)
def low (w s : Nat) := pack (first s%2^w) (second s%2^w)
def overlay (d e : Layer) := d.allows fun s => !d.keep s ||
  [0,1].all fun b => [0,1].all fun c =>
    let u := extend s b c
    !d.keep (low d.width u) || e.valid u

private theorem overlay_sound {d e : Layer} (ok : overlay d e=true) {a b : Nat}
    (ha : a<512) (high : d.keep (pack (a/2) (b/2))=true)
    (small : d.keep (pack (a%2^d.width) (b%2^d.width))=true) : e.valid (pack a b)=true := by
  have n := checked ok (Bool.and_eq_true_iff.mp high).1
  simp only [high,Bool.not_true,Bool.false_or] at n
  have bit (x : Nat) : x%2 ∈ ([0,1]:List Nat) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp n _ (bit a)) _ (bit b)
  have ext : extend (pack (a/2) (b/2)) (a%2) (b%2)=pack a b := by
    simp only [extend,unpack1 _ _ (by omega : a/2<512),unpack2 _ _ (by omega : a/2<512)]
    congr 1 <;> omega
  simpa [ext,low,unpack1 a b ha,unpack2 a b ha,small] using h

def Bounds (row : Rows) := ∀ w j t,3≤w → w+j≤9 → row w j t<2^w
def Steps (row : Rows) := ∀ w j t,3≤w → w+j≤9 →
  ∃ a b : Bool,row w j (t+1)=stripStep w a b (row w j t)
def Splits (row : Rows) := ∀ w j t,3≤w → w+1+j≤9 →
  row (w+1) j t / 2=row w (j+1) t ∧ row (w+1) j t % 2^w=row w j t
def Nonperiodic (row : Rows) := ∀ w j k,3≤w → w+j≤9 → k+1<w →
  ∀ T Q,0<Q → (∀ t,T≤t → mask (row w j (t+Q) >>> k)=mask (row w j t >>> k)) → False

def pairRow (row : Rows) (P w j t : Nat) := pack (row w j t) (row w j (t+P))
def Good (d : Layer) (row : Rows) (P : Nat) := ∀ j,d.width+j≤9 →
  ∃ T,∀ t,T≤t → d.keep (pairRow row P d.width j t)=true

private theorem smallRow {row : Rows} (bounds : Bounds row) {w j : Nat} (t : Nat)
    (hw : 3≤w) (hj : w+j≤9) : row w j t<512 :=
  Nat.lt_of_lt_of_le (bounds w j t hw hj) (Nat.pow_le_pow_right (by decide) (by omega : w≤9))

theorem settle (d : Layer) (ok : d.graphOK=true) (row : Rows) (P : Nat) (pos : 0<P)
    (hw : 3≤d.width) (j : Nat) (hj : d.width+j≤9)
    (bounds : Bounds row) (steps : Steps row) (jen : Nonperiodic row)
    (valid : ∃ T,∀ t,T≤t → d.valid (pairRow row P d.width j t)=true) :
    ∃ T,∀ t,T≤t → d.keep (pairRow row P d.width j t)=true := by
  let f := pairRow row P d.width j
  let r := row d.width j
  have a (t : Nat) : first (f t)=r t := unpack1 _ _ (smallRow bounds t hw hj)
  have b (t : Nat) : second (f t)=r (t+P) := unpack2 _ _ (smallRow bounds t hw hj)
  obtain ⟨T,v⟩ := valid
  have nodeAt (t : Nat) (ht : T≤t) : d.node (f t)=true :=
    (Bool.and_eq_true_iff.mp (checked ok (v t ht))).1
  have edges (t : Nat) (ht : T≤t) : d.edge (f t) (f (t+1))=true := by
    have n := (Bool.and_eq_true_iff.mp (checked ok (v t ht))).2
    obtain ⟨u,z,stepA⟩ := steps d.width j t hw hj
    obtain ⟨u',z',stepB⟩ := steps d.width j (t+P) hw hj
    have mem (q : Bool) : q ∈ [false,true] := by cases q <;> simp
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp n u (mem u)) z (mem z)) u' (mem u')) z' (mem z')
    change d.edge (f t) (pack (r (t+1)) (r (t+1+P)))=true
    change r (t+1)=stripStep d.width u z (r t) at stepA
    change r (t+P+1)=stripStep d.width u' z' (r (t+P)) at stepB
    rw [stepA,show t+1+P=t+P+1 by omega,stepB]
    change d.edge (f t) (pack (stripStep d.width u z (first (f t)))
      (stripStep d.width u' z' (second (f t))))=true at e
    simpa only [a t,b t] using e
  have contract (t : Nat) (ht : T≤t) : d.rank (f (t+1))≤d.rank (f t) ∧
      (d.rank (f (t+1))=d.rank (f t) → d.per (f t)≠0 → d.per (f t)≠63 →
        d.phase (f (t+1))=(d.phase (f t)+1)%d.per (f t)) := by
    have e := edges t ht
    have vn : d.valid (f (t+1))=true := v _ (by omega)
    simp only [Layer.edge,vn,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at e
    exact ⟨e.1,fun eq n0 n63=>by rcases e.2 with ((h|h)|h)|h <;> omega⟩
  obtain ⟨U,hu,stable⟩ := antitone_eventually_const (fun t=>d.rank (f t)) T (fun t ht=>(contract t ht).1)
  let Q := d.per (f U)
  let k := d.site (f U)
  let side := d.side (f U)
  have per (t : Nat) (ht : U≤t) : d.per (f t)=Q := by simp [Layer.per,Q,stable t ht]
  have site (t : Nat) (ht : U≤t) : d.site (f t)=k := by simp [Layer.site,k,stable t ht]
  have layer (t : Nat) (ht : U≤t) : d.side (f t)=side := by simp [Layer.side,side,stable t ht]
  by_cases zero : Q=0
  · refine ⟨U,fun t ht=>Bool.and_eq_true_iff.mpr ⟨v t (by omega),?_⟩⟩
    exact beq_iff_eq.mpr ((per t ht).trans zero)
  have info (t : Nat) (ht : U≤t) : k+1<d.width ∧
      (if Q=63 then ob (f t) k 0 == ob (f t) k 1 else
       decide (d.phase (f t)<Q) && ob (f t) k side == d.digit (f t))=true := by
    have n := nodeAt t (by omega)
    simpa [Layer.node,per t ht,site t ht,layer t ht,zero] using n
  have hk := (info U (by omega)).1
  exfalso
  by_cases shared : Q=63
  · apply jen d.width j k hw hj hk U P pos
    intro t ht
    have eq := (info t ht).2
    simpa [shared,ob,a t,b t] using (beq_iff_eq.mp (show
      (ob (f t) k 0 == ob (f t) k 1)=true by simpa [shared] using eq)).symm
  · have readAt (t : Nat) (ht : U≤t) : d.phase (f t)<Q ∧ ob (f t) k side=
        ((d.spec (d.rank (f U))/2048) >>> (2*d.phase (f t)))%4 := by
      simpa [shared,Layer.digit,stable t ht] using (info t ht).2
    have periodic (t : Nat) (ht : U≤t) : ob (f (t+Q)) k side=ob (f t) k side := by
      have step (i : Nat) : d.phase (f (t+i))=(d.phase (f t)+i)%Q := by
        induction i with
        | zero => simp [Nat.mod_eq_of_lt (readAt t ht).1]
        | succ i ih =>
          have eq := (stable (t+i+1) (by omega)).trans (stable (t+i) (by omega)).symm
          have ps := per (t+i) (by omega)
          have add := (contract (t+i) (by omega)).2 eq (by omega) (by omega)
          rw [ps,ih] at add
          simpa only [Nat.mod_add_mod,Nat.add_assoc] using add
      have eq := step Q
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (readAt t ht).1] at eq
      rw [(readAt (t+Q) (by omega)).2,(readAt t ht).2,eq]
    by_cases west : side=0
    · apply jen d.width j k hw hj hk U Q (by omega)
      intro t ht
      simpa [ob,west,a] using periodic t ht
    · apply jen d.width j k hw hj hk (U+P) Q (by omega)
      intro t ht
      have eq := periodic (t-P) (by omega)
      simpa [ob,west,b,show t-P+P=t by omega,show t-P+Q+P=t+Q by omega] using eq

theorem carry (d e : Layer) (ok : overlay d e=true) (graph : e.graphOK=true)
    (adj : e.width=d.width+1) (hw : 3≤d.width) (row : Rows) (P : Nat) (pos : 0<P)
    (bounds : Bounds row) (steps : Steps row) (split : Splits row)
    (jen : Nonperiodic row) (old : Good d row P) : Good e row P := by
  intro j hj
  apply settle e graph row P pos (by omega) j hj bounds steps jen
  obtain ⟨U,hu⟩ := old j (by omega)
  obtain ⟨V,hv⟩ := old (j+1) (by omega)
  refine ⟨max U V,fun t ht=>?_⟩
  let a := row e.width j t
  let b := row e.width j (t+P)
  have lo := split d.width j t hw (by omega)
  have hi := split d.width j (t+P) hw (by omega)
  rw [←adj] at lo hi
  change e.valid (pack a b)=true
  apply overlay_sound ok (smallRow bounds t (by omega) hj)
  · simpa only [a,b,lo.1,hi.1] using (show d.keep (pack (row d.width (j+1) t) (row d.width (j+1) (t+P)))=true from hv t (by omega))
  · simpa only [a,b,lo.2,hi.2] using (show d.keep (pack (row d.width j t) (row d.width j (t+P)))=true from hu t (by omega))

end TriangleProduct

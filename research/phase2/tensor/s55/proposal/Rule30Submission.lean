import Ruliology.CellularAutomata.Rule30Prize

/-! The verifier lacks Rule30EdgeLocation by Trevor Cappallo and OpenAI Codex.
We use lines 24–289 of the kit at 9673e6d. New proofs begin in Rule30CalendarBreaks. -/
open Ruliology.CellularAutomata
namespace Rule30Submission.Rule30EdgeLocation

open Rule30Jen

abbrev Diagram := Nat → Int → Bool

/-- Coordinates count east from the moving leftmost black. -/
def Law (x : Diagram) : Prop := ∀ t i,
  x (t+1) i = rule (x t (i-2)) (x t (i-1)) (x t i)

def Edge (x : Diagram) : Prop := x 0 0 = true ∧ ∀ i < 0, x 0 i = false

def Cycles (x : Diagram) (b : Int) (P : Nat) : Prop :=
  ∀ t, x (t+P) b = x t b ∧ x (t+P) (b-1) = x t (b-1)

def SameWord (x y : Diagram) (b a : Int) (w : Nat) : Prop :=
  ∀ i : Nat, i < w → x 0 (b-i) = y 0 (a-i)

private theorem cone {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {w : Nat} (eq : SameWord x y b a w) (t i : Nat) (room : i+2*t < w) :
    x t (b-i) = y t (a-i) := by
  induction t generalizing i with
  | zero => exact eq i (by omega)
  | succ t ih =>
    rw [hx, hy, show b-i-2 = b-↑(i+2 : Nat) by omega,
      show a-i-2 = a-↑(i+2 : Nat) by omega,
      show b-i-1 = b-↑(i+1 : Nat) by omega,
      show a-i-1 = a-↑(i+1 : Nat) by omega, ih (i+2) (by omega),
      ih (i+1) (by omega), ih i (by omega)]

private theorem undo {x : Diagram} (hx : Law x) (t : Nat) (i : Int) :
    x t (i-2) = xor (x (t+1) i) (x t (i-1) || x t i) := by
  rw [hx]
  cases x t (i-2) <;> cases x t (i-1) <;> cases x t i <;> rfl

/-- Only the two terminal diagonals on each side need a known cycle. -/
theorem recover {x y : Diagram} (hx : Law x) (hy : Law y)
    {b a : Int} {P : Nat} (hp : 0 < P) (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) (i t : Nat) :
    x t (b-i) = y t (a-i) := by
  have ends : ∀ k, x k b = y k a ∧ x k (b-1) = y k (a-1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < P
      · constructor
        · simpa using cone hx hy eq k 0 (by omega)
        · simpa using cone hx hy eq k 1 (by omega)
      obtain ⟨j,rfl⟩ : ∃ j, k = j+P := ⟨k-P,by omega⟩
      rw [(px j).1,(py j).1,(px j).2,(py j).2]
      exact ih j (by omega)
  suffices h : ∀ d : Nat, ∀ k, x k (b-d) = y k (a-d) ∧
      x k (b-d-1) = y k (a-d-1) from (h i t).1
  intro d
  induction d with
  | zero => simpa using ends
  | succ d ih =>
    intro k
    rw [show b-↑(d+1 : Nat) = b-d-1 by omega,
        show a-↑(d+1 : Nat) = a-d-1 by omega]
    refine ⟨(ih k).2,?_⟩
    rw [show b-d-1-1 = b-d-2 by omega, show a-d-1-1 = a-d-2 by omega,
      undo hx k (b-d),undo hy k (a-d),(ih (k+1)).1,(ih k).2,(ih k).1]

/-- Distinct endpoints at or east of the edge cannot have equal words.
The second endpoint may even be outside the occupied region. -/
theorem locate {x y : Diagram} (hx : Law x) (hy : Law y) (ex : Edge x) (ey : Edge y)
    {b a : Int} (hb : 0 ≤ b) {P : Nat} (hp : 0 < P)
    (px : Cycles x b P) (py : Cycles y a P)
    (eq : SameWord x y b a (2*P)) : b = a := by
  by_cases h : a < b
  · have e := recover hx hy hp px py eq b.toNat 0
    rw [show b-↑b.toNat = 0 by omega,ex.1,ey.2 _ (by omega)] at e
    contradiction
  by_cases g : b < a
  · have e := recover hx hy hp px py eq a.toNat 0
    rw [show a-↑a.toNat = 0 by omega,ey.1,ex.2 _ (by omega)] at e
    contradiction
  omega

/-- The singleton viewed from the edge at starting age s. -/
def frame (s : Nat) : Diagram := fun t i => cell (s+t) (i-↑(s+t))

theorem frame_law (s : Nat) : Law (frame s) := by
  intro t i
  simp only [frame,←Nat.add_assoc]
  rw [cell,show i-↑(s+t+1 : Nat)-1 = i-↑(s+t : Nat)-2 by omega,
    show i-↑(s+t+1 : Nat)+1 = i-↑(s+t : Nat) by omega,
    show i-↑(s+t+1 : Nat) = i-↑(s+t : Nat)-1 by omega,
    show i-2-↑(s+t : Nat) = i-↑(s+t : Nat)-2 by omega,
    show i-1-↑(s+t : Nat) = i-↑(s+t : Nat)-1 by omega]

theorem frame_edge (s : Nat) : Edge (frame s) := by
  constructor
  · simpa [frame] using cell_left_edge s
  intro i hi
  exact cell_eq_false_of_lt _ _ (by omega)

/-- A staggered settling certificate. Diagonal j at or below K needs
to cycle by age s-(K-j). Negative indices are always white. -/
def Settled (K P s : Nat) : Prop :=
  ∀ (j : Int) (v : Nat), 0 ≤ j → j ≤ K → (s : Int) + j ≤ v + (K : Int) →
    frame v P j = frame v 0 j

theorem settled_later {K P s v : Nat} (h : Settled K P s) (hv : s ≤ v) :
    Settled K P v := by
  intro j a lo hi age
  exact h j a lo hi (by omega)

private theorem cycles_at {K P s u : Nat} (h : Settled K P s) (hu : u ≤ s) :
    Cycles (frame u) ((K:Int) - s + u) P := by
  intro t
  have atSite : ∀ j : Int, j ≤ (K:Int)-s+u →
      frame u (t+P) j = frame u t j := by
    intro j hj
    by_cases lo : 0 ≤ j
    · simpa only [frame,Nat.add_zero,Nat.add_assoc] using
        h j (u+t) lo (by omega) (by omega)
    unfold frame
    rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt (u+t) _ (by omega)]
  exact ⟨atSite _ (by omega),atSite _ (by omega)⟩

/-- A certificate for one prefix rules out a matching horizontal block
at the same physical sites at *any* earlier age. -/
theorem horizontal_separation {K P s u : Nat} (hp : 0 < P)
    (h : Settled K P s) (hu : u < s) :
    ∃ i : Nat, i < 2*P ∧ cell s ((K:Int)-s-i) ≠ cell u ((K:Int)-s-i) := by
  apply Classical.byContradiction
  intro bad
  have eq : SameWord (frame s) (frame u) ((K:Int)-s+s) ((K:Int)-s+u) (2*P) := by
    intro i hi
    simp only [frame,Nat.add_zero]
    rw [show (K:Int)-s+s-i-s = (K:Int)-s-i by omega,
        show (K:Int)-s+u-i-u = (K:Int)-s-i by omega]
    exact Classical.byContradiction fun e => bad ⟨i,hi,e⟩
  have he := locate (frame_law s) (frame_law u) (frame_edge s) (frame_edge u)
    (by omega) hp (cycles_at h (Nat.le_refl s)) (cycles_at h (Nat.le_of_lt hu)) eq
  omega

/-- The three possible observations are 00, 01 and 11. -/
def mask (t : Nat) (i : Int) := cell t i || cell t (i+1)
def observed (t : Nat) := (cell t 0,mask t 0)

private theorem west {s u n : Nat}
    (hc : ∀ k ≤ n, cell (s+k) 0 = cell (u+k) 0)
    (hm : ∀ k < n, mask (s+k) 0 = mask (u+k) 0) (d k : Nat) (room : d+k ≤ n) :
    cell (s+k) (-(d:Int)) = cell (u+k) (-(d:Int)) ∧
    (d+k < n → mask (s+k) (-(d:Int)) = mask (u+k) (-(d:Int))) := by
  induction d generalizing k with
  | zero => simpa using And.intro (hc k (by omega)) (hm k)
  | succ d ih =>
    have e := ih k (by omega)
    have f := ih (k+1) (by omega)
    have g : cell (s+k) (-(d:Int)-1) = cell (u+k) (-(d:Int)-1) := by
      rw [cell_left,cell_left (u+k),Nat.add_assoc,Nat.add_assoc,
          f.1,show (cell (s+k) (-(d:Int)) || cell (s+k) (-(d:Int)+1)) =
            (cell (u+k) (-(d:Int)) || cell (u+k) (-(d:Int)+1)) from e.2 (by omega)]
    rw [show -↑(d+1 : Nat) = -(d:Int)-1 by omega]
    refine ⟨g,fun _ => ?_⟩
    unfold mask
    rw [show -(d:Int)-1+1 = -(d:Int) by omega,g,e.1]

/-- An extra matched center reading gives one more cell of reconstruction. -/
theorem mask_bound {K P s u n : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P s) (hu : u < s)
    (hc : ∀ k ≤ n, cell (s+k) 0 = cell (u+k) 0)
    (hm : ∀ k < n, mask (s+k) 0 = mask (u+k) 0) :
    n + K + 2 ≤ s + 2*P := by
  obtain ⟨i,hi,ne⟩ := horizontal_separation hp h hu
  apply Classical.byContradiction
  intro big
  have e := (west hc hm (s-K+i) 0 (by omega)).1
  rw [show -↑(s-K+i : Nat) = (K:Int)-s-i by omega] at e
  exact ne e

/-- A single certificate applies to all future dates and all lags. -/
theorem repeat_bound {K P S s u n : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P S) (hs : S ≤ s) (hu : u < s)
    (eq : ∀ k < n, observed (s+k) = observed (u+k)) :
    n + K + 1 ≤ s + 2*P := by
  cases n with
  | zero => omega
  | succ n =>
    have e := mask_bound (n:=n) hp hK (settled_later h hs) hu
      (fun k hk => congrArg Prod.fst (eq k (by omega)))
      (fun k hk => congrArg Prod.snd (eq k (by omega)))
    omega

/-- Under a center match, a simultaneous disagreement at both neighbors
must be visible on a white date before the indicated deadline. -/
theorem white_witness {K P s u : Nat} (hp : 0 < P) (hK : K ≤ s)
    (h : Settled K P s) (hu : u < s)
    (hc : ∀ k < s-K+2*P, cell (s+k) 0 = cell (u+k) 0) :
    ∃ k, k+1 < s-K+2*P ∧ cell (s+k) 0 = false ∧ cell (u+k) 0 = false ∧
      cell (s+k) 1 ≠ cell (u+k) 1 ∧ cell (s+k) (-1) ≠ cell (u+k) (-1) := by
  apply Classical.byContradiction
  intro bad
  have hm : ∀ k < s-K+2*P-1, mask (s+k) 0 = mask (u+k) 0 := by
    intro k hk
    apply Classical.byContradiction
    intro diff
    apply bad
    refine ⟨k,by omega,?_⟩
    have a := hc k (by omega)
    have b := hc (k+1) (by omega)
    rw [show (-1 : Int) = 0-1 by decide,cell_left,cell_left (u+k),
      Nat.add_assoc,Nat.add_assoc,b,a]
    simp only [mask,Int.zero_add,a] at diff
    simp only [Int.zero_add]
    revert diff
    cases cell (u+k) 0 <;> cases cell (s+k) 1 <;> cases cell (u+k) 1 <;>
      cases cell (u+(k+1)) 0 <;> decide
  have e := mask_bound hp hK h hu (fun k hk => hc k (by omega)) hm
  omega

/-- Packed left edge, least significant bit first. -/
def packed : Nat → Nat
  | 0 => 1
  | t+1 => let a := packed t
           (a <<< 2) ^^^ ((a <<< 1) ||| a)

private theorem packed_bit (t i : Nat) :
    (packed t).testBit i = frame 0 t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => simp [packed,frame,cell,Nat.testBit_succ] <;> omega
  | succ t ih =>
    rw [packed,frame_law]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
    have neg (j : Int) (h : j < 0) : frame 0 t j = false :=
      cell_eq_false_of_lt _ _ (by omega)
    match i with
    | 0 => simp [ih,neg,rule]
    | 1 => simp [ih,neg,rule]
    | j+2 =>
      rw [show (↑(j+2 : Nat) : Int)-2 = ↑j by omega,
          show (↑(j+2 : Nat) : Int)-1 = ↑(j+1 : Nat) by omega]
      simp [ih,rule]

/-- A single return modulo 2^(K+1) certifies the entire future.
The conservative age K+T works even if no earlier fronts are known. -/
theorem of_return {K P T : Nat}
    (eq : packed (T+P) % 2^(K+1) = packed T % 2^(K+1)) :
    Settled K P (K+T) := by
  have same : ∀ t, ∀ i : Int, i ≤ K → frame T (t+P) i = frame T t i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      by_cases lo : 0 ≤ i
      · have e := congrArg (fun a : Nat => a.testBit i.toNat) eq
        simp only [Nat.testBit_mod_two_pow,show i.toNat < K+1 by omega,
          decide_true,Bool.true_and,packed_bit] at e
        simpa [frame,Int.toNat_of_nonneg lo] using e
      unfold frame
      rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt (T+0) _ (by omega)]
    | succ t ih =>
      intro i hi
      rw [show t+1+P = t+P+1 by omega,frame_law,frame_law T t,
          ih _ (by omega),ih _ (by omega),ih _ hi]
  intro j v lo hi age
  have e := same (v-T) j hi
  simp only [frame,←Nat.add_assoc,show T+(v-T) = v by omega,Nat.add_zero] at e ⊢
  exact e
end Rule30Submission.Rule30EdgeLocation


namespace Rule30Submission.Rule30CalendarBreaks

variable {α : Type} {D : (Nat → α) → Prop} {x f g : Nat → α} {p d w k u v : Nat}

def Cyclic (D : (Nat → α) → Prop) (p : Nat) : Prop :=
  ∀ f, D f → ∀ i, f (i+p) = f i

def Reads (x f : Nat → α) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → x i = f i

def Identifies (D : (Nat → α) → Prop) (d : Nat) : Prop :=
  ∀ f g, D f → D g → ∀ a, Reads f g a d → f = g

def Hit (D : (Nat → α) → Prop) (x : Nat → α) (w a : Nat) : Prop :=
  ∃ f, D f ∧ Reads x f a w

def Misses (D : (Nat → α) → Prop) (x : Nat → α) (w a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → ¬ Hit D x w i

/-- Neighbouring successes agree on their whole reference if the overlap suffices. -/
theorem join (key : Identifies D d) (df : D f) (dg : D g)
    (left : Reads x f u w) (right : Reads x g v w)
    (ord : u ≤ v) (room : v+d ≤ u+w) : f = g :=
  key f g df dg v fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))

/-- A change between two references excludes every intervening start
which overlaps both given windows by at least d letters. -/
theorem between (key : Identifies D d) (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g v w)
    (short : v+d ≤ u+w+1) : ∀ i, u < i → i < v → ¬ Hit D x w i := by
  rintro i lo hi ⟨h,dh,hit⟩
  exact diff ((join key df dh left hit (by omega) (by omega)).trans
    (join key dh dg hit right (by omega) (by omega)))

private theorem lastHit (D : (Nat → α) → Prop) (x : Nat → α) (w k : Nat)
    (some : ∃ j, j ≤ k ∧ Hit D x w j) :
    ∃ j, j ≤ k ∧ Hit D x w j ∧ ∀ t, j < t → t ≤ k → ¬ Hit D x w t := by
  induction k with
  | zero =>
    obtain ⟨j,l,h⟩ := some
    exact ⟨j,l,h,by intros; omega⟩
  | succ k ih =>
    by_cases e : Hit D x w (k+1)
    · exact ⟨k+1,by omega,e,by intros; omega⟩
    obtain ⟨i,h,g⟩ := some
    have ne : i ≠ k+1 := fun eq => e (eq ▸ g)
    obtain ⟨j,l,a,b⟩ := ih ⟨i,by omega,g⟩
    exact ⟨j,by omega,a,fun t lo hi ok =>
      b t lo (by have : t ≠ k+1 := fun eq => e (eq ▸ ok); omega) ok⟩

/-- A slip forces w-d failed starts. Their first start is close enough
to the slip to locate the two flanking windows in the equality case. -/
theorem detect (cyc : Cyclic D p) (key : Identifies D d) (dp : d ≤ p)
    (pw : p ≤ w) (early : w-d ≤ k+1) (slip : x k ≠ x (k+p)) :
    ∃ s, k+1 ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d) := by
  by_cases h : ∃ i, k+1 ≤ i+(w-d) ∧ i ≤ k ∧ Hit D x w i
  · obtain ⟨i,lo,hi,ok⟩ := h
    obtain ⟨j,lj,⟨f,df,F⟩,last⟩ := lastHit D x w k ⟨i,hi,ok⟩
    have ij : i ≤ j := Nat.le_of_not_gt fun lt => last i lt hi ok
    have gap : j+w ≤ k+p := by
      apply Nat.le_of_not_gt
      intro ne
      apply slip
      rw [F k lj (by omega), F (k+p) (by omega) (by omega), cyc f df]
    refine ⟨j+1,by omega,by omega,?_⟩
    intro t l r good
    by_cases htk : t ≤ k
    · exact last t (by omega) htk good
    obtain ⟨g,dg,G⟩ := good
    have eq := join key df dg F G (by omega) (by omega)
    apply slip
    rw [F k lj (by omega),G (k+p) (by omega) (by omega),← eq,cyc f df]
  · exact ⟨k+1-(w-d),by omega,by omega,fun i l r ok => h ⟨i,by omega,by omega,ok⟩⟩

/-- A shortest switch starts at u, with the next hit at u+w-d+1.
The mask specifies all internal comparisons, including both ends. -/
structure Switch (D : (Nat → α) → Prop) (x : Nat → α) (p d w u : Nat) : Prop where
  rejected : Misses D x w (u+1) (w-d)
  records : ∃ f g, D f ∧ D g ∧ f ≠ g ∧ Reads x f u w ∧ Reads x g (u+w-d+1) w ∧
    Reads f g (u+w-d+1) (d-1) ∧
    x (u+w-p) ≠ x (u+w) ∧ x (u+w-d) ≠ x (u+w-d+p) ∧
    ∀ t, u ≤ t → t+p < u+w-d+1+w →
      (x t ≠ x (t+p) ↔ u+w-p ≤ t ∧ t ≤ u+w-d ∧ f t ≠ g t)

theorem switch_of_hits (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pw : p ≤ w)
    (df : D f) (dg : D g) (diff : f ≠ g)
    (left : Reads x f u w) (right : Reads x g (u+w-d+1) w) :
    Switch D x p d w u := by
  have overlap : Reads f g (u+w-d+1) (d-1) := fun i lo hi =>
    (left i (by omega) (by omega)).symm.trans (right i lo (by omega))
  have a : f (u+w) ≠ g (u+w) := by
    intro e
    apply diff
    apply key f g df dg (u+w-d+1)
    intro i lo hi
    by_cases l : i=u+w
    · exact l.symm ▸ e
    · exact overlap i lo (by omega)
  have b : f (u+w-d) ≠ g (u+w-d) := by
    intro e
    apply diff
    apply key f g df dg (u+w-d)
    intro i lo hi
    by_cases l : i=u+w-d
    · exact l.symm ▸ e
    · exact overlap i (by omega) (by omega)
  refine ⟨fun t lo hi => between key df dg diff left right (by omega) t (by omega) (by omega),
    f,g,df,dg,diff,left,right,overlap,?_,?_,?_⟩
  · rw [left _ (by omega) (by omega), right _ (by omega) (by omega)]
    have eq := cyc f df (u+w-p)
    rw [Nat.sub_add_cancel (by omega : p ≤ u+w)] at eq
    rwa [← eq]
  · rw [left _ (by omega) (by omega),right _ (by omega) (by omega),cyc g dg]
    exact b
  · intro i lo hi
    by_cases l : i+p < u+w
    · rw [left i lo (by omega),left _ (by omega) l,cyc f df]
      simp [show ¬ u+w-p ≤ i by omega]
    by_cases r : u+w-d+1 ≤ i
    · rw [right i r (by omega),right _ (by omega) hi,cyc g dg]
      simp [show ¬ i ≤ u+w-d by omega]
    rw [left i lo (by omega),right _ (by omega) hi,cyc g dg]
    simp [show u+w-p ≤ i by omega,show i ≤ u+w-d by omega]

/-- Either the run extends or its full transition is determined by a pair
of distinct calendars with exactly d-1 shared letters at the join. -/
theorem alternative (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (early : w-d ≤ k) (slip : x k ≠ x (k+p)) :
    (∃ s, k ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d+1)) ∨
    ∃ u, u+w-p ≤ k ∧ k ≤ u+w-d ∧ Switch D x p d w u := by
  obtain ⟨s,l,r,bad⟩ := detect cyc key dp pw (by omega) slip
  by_cases left : Hit D x w (s-1)
  · by_cases right : Hit D x w (s+(w-d))
    · obtain ⟨f,df,F⟩ := left
      obtain ⟨g,dg,G⟩ := right
      rw [show s+(w-d) = s-1+w-d+1 by omega] at G
      refine Or.inr ⟨s-1,by omega,by omega,
        switch_of_hits cyc key pos dp pw df dg ?_ F G⟩
      intro e
      apply slip
      rw [F _ (by omega) (by omega),G (k+p) (by omega) (by omega),← e,cyc f df]
    · exact Or.inl ⟨s,by omega,r,fun i a b h => by
        by_cases eq : i=s+(w-d)
        · exact right (eq ▸ h)
        · exact bad i a (by omega) h⟩
  · exact Or.inl ⟨s-1,by omega,by omega,fun i a b h => by
      by_cases eq : i=s-1
      · exact left (eq ▸ h)
      · exact bad i (by omega) (by omega) h⟩

/-- Shortest switches survive shrinking both windows toward the common seam. -/
theorem trim {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (sw : Switch D x p d w u) : Switch D x p d b (u+w-b) := by
  obtain ⟨f,g,df,dg,ne,F,G,_⟩ := sw.records
  apply switch_of_hits cyc key pos dp pb df dg ne
  · exact fun i lo hi => F i (by omega) (by omega)
  · exact fun i lo hi => G i (by omega) (by omega)

/-- One exclusion at a fixed width improves every wider test.
Only switches whose discrepancy interval covers k need be excluded. -/
theorem longer {b : Nat} (cyc : Cyclic D p) (key : Identifies D d)
    (pos : 0 < d) (dp : d ≤ p) (pb : p ≤ b) (bw : b ≤ w)
    (early : w-d ≤ k) (slip : x k ≠ x (k+p))
    (no : ∀ v, v+b-p ≤ k → k ≤ v+b-d → ¬ Switch D x p d b v) :
    ∃ s, k ≤ s+(w-d) ∧ s+w ≤ k+p+1 ∧ Misses D x w s (w-d+1) := by
  rcases alternative cyc key pos dp (by omega : p ≤ w) early slip with h | ⟨u,l,r,sw⟩
  · exact h
  · exact (no (u+w-b) (by omega) (by omega) (trim cyc key pos dp pb bw sw)).elim

private theorem shift (cyc : Cyclic D p) (df : D f) (i n : Nat) :
    f (i+n*p) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,cyc f df,ih]

/-- Any unequal pair with an ambiguous overlap of length d-1 gives a real
stream with precisely w-d failures in total, at any requested minimum age. -/
theorem realize (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (df : D f) (dg : D g) (diff : f ≠ g)
    {b : Nat} (agree : Reads f g b (d-1)) (age : Nat) :
    ∃ (y : Nat → α) (j : Nat), age ≤ j ∧ Switch D y p d w j ∧
      (∀ t, y t = if t < j+w then f t else g t) ∧
      (∀ t, ¬ Hit D y w t ↔ j < t ∧ t ≤ j+w-d) ∧
      ∀ t, y t ≠ y (t+p) ↔ j+w-p ≤ t ∧ t ≤ j+w-d ∧ f t ≠ g t := by
  let n := age+w+1
  have big : age+w+1 ≤ n*p := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ p by omega)
    rw [Nat.mul_one] at h
    exact h
  let j := b+n*p-(w-d+1)
  have lj : age ≤ j := by unfold j; omega
  have start : j+w-d+1 = b+n*p := by unfold j; omega
  let y := fun t => if t < j+w then f t else g t
  have left : ∀ i, i < j+w → y i = f i := fun i h => ite_eq_left h
  have right (i : Nat) (hi : j+w-d+1 ≤ i) : y i = g i := by
    by_cases lt : i < j+w
    · rw [left _ lt]
      have a := agree (i-n*p) (by omega) (by omega)
      have s := shift cyc df (i-n*p) n
      have t := shift cyc dg (i-n*p) n
      rw [Nat.sub_add_cancel (by omega : n*p ≤ i)] at s t
      exact s.trans (a.trans t.symm)
    · exact ite_eq_right lt
  have sw := switch_of_hits (x:=y) (u:=j) cyc key pos dp pw df dg diff
    (fun i _ hi => left i hi) (fun i lo _ => right i lo)
  refine ⟨y,j,lj,sw,fun _ => rfl,?_,?_⟩
  · intro t
    constructor
    · intro bad
      by_cases l : t ≤ j
      · exact (bad ⟨f,df,fun i _ hi => left i (by omega)⟩).elim
      by_cases r : t ≤ j+w-d
      · exact ⟨by omega,r⟩
      · exact (bad ⟨g,dg,fun i lo _ => right i (by omega)⟩).elim
    · rintro ⟨l,r⟩
      exact sw.rejected t (by omega) (by omega)
  · intro t
    by_cases l : t+p < j+w
    · rw [left t (by omega),left _ l,cyc f df]
      simp [show ¬ j+w-p ≤ t by omega]
    by_cases r : j+w-d+1 ≤ t
    · rw [right t r,right _ (by omega),cyc g dg]
      simp [show ¬ t ≤ j+w-d by omega]
    rw [left _ (by omega),right _ (by omega),cyc g dg]
    simp [show j+w-p ≤ t by omega, show t ≤ j+w-d by omega]

/-- If d is the least recognition length, no positive improvement of the
failure count is possible, even when early discrepancies are ignored. -/
theorem sharp (cyc : Cyclic D p) (key : Identifies D d) (pos : 0 < d)
    (dp : d ≤ p) (pw : p ≤ w) (prev : ¬ Identifies D (d-1)) (age : Nat) :
    ∃ (y : Nat → α) (k : Nat), age ≤ k ∧ y k ≠ y (k+p) ∧
      (∃ s, Misses D y w s (w-d)) ∧ ∀ s, ¬ Misses D y w s (w-d+1) := by
  apply Classical.byContradiction
  intro no
  apply prev
  intro f g df dg b agree
  apply Classical.byContradiction
  intro diff
  obtain ⟨y,j,l,sw,_,bad,_⟩ := realize cyc key pos dp pw df dg diff agree age
  obtain ⟨_,_,_,_,_,_,_,_,first,_⟩ := sw.records
  refine no ⟨y,j+w-p,by omega,by rwa [Nat.sub_add_cancel (by omega : p ≤ j+w)],⟨j+1,sw.rejected⟩,?_⟩
  intro s h
  have a := (bad s).mp (h s (by omega) (by omega))
  have z := (bad (s+(w-d))).mp (h _ (by omega) (by omega))
  omega

open Rule30EdgeLocation

/-- The same discrepancy works simultaneously for every dictionary and
every window width for which the requested lookback is available. -/
theorem observed_detect {a K P S : Nat} (cert : Settled K P S)
    (hp : 0 < P) (lag : 0 < p) (width : K ≤ a+p) (age : S ≤ a+p) :
    ∃ k, a ≤ k ∧ k+K+1 ≤ 2*a+p+2*P ∧ observed k ≠ observed (k+p) ∧
      ∀ (C : (Nat → Bool × Bool) → Prop) (r n : Nat),
        Cyclic C p → Identifies C r → r ≤ p → p ≤ n → n-r ≤ a+1 →
        ∃ s, k+1 ≤ s+(n-r) ∧ s+n ≤ k+p+1 ∧ Misses C observed n s (n-r) := by
  have ex : ∃ i, i < a+p+2*P-K ∧ observed (a+i) ≠ observed (a+i+p) := by
    apply Classical.byContradiction
    intro no
    have rep : ∀ i < a+p+2*P-K, observed (a+p+i) = observed (a+i) := by
      intro i hi
      rw [show a+p+i=a+i+p by omega]
      exact Eq.symm (Classical.byContradiction fun e => no ⟨i,hi,e⟩)
    have lim := repeat_bound hp width cert age (by omega : a < a+p) rep
    omega
  obtain ⟨i,l,ne⟩ := ex
  exact ⟨a+i,by omega,by omega,ne,fun _ _ _ c h r w m => detect c h r w (by omega) ne⟩

/-- With no assumption on the single seed, w-d consecutive failures occur
after every date a. Only the centre and its white-time neighbour are read. -/
theorem observed_run {C : (Nat → Bool × Bool) → Prop} (cyc : Cyclic C p)
    (key : Identifies C d) (lag : 0 < p) (dp : d ≤ p) (pw : p ≤ w)
    (room : d < w) (a : Nat) :
    ∃ s, a ≤ s ∧ s+d ≤ 2*a+(w-d)+2*p ∧ Misses C observed w s (w-d) := by
  obtain ⟨k,lo,hi,_,all⟩ := observed_detect (a:=a+(w-d)-1)
    (of_return (K:=0) (P:=1) (T:=0) (by decide)) (by decide) lag (by omega) (by omega)
  obtain ⟨s,l,r,bad⟩ := all C d w cyc key dp pw (by omega)
  exact ⟨s,by omega,by omega,bad⟩

/-! ## A 31-sample switch on an externally driven eastern row

The phases and recognition proof are from Rule30Quiet, PR 788.
The bit update is rightStep from Rule30GateTrapBranching, by
Tigran Nersissian with ChatGPT and Claude, kit 9673e6d. -/

def motif (i : Nat) : Bool :=
  decide (i % 28 = 0 ∨ i % 28 = 3 ∨ i % 28 = 6 ∨ i % 28 = 16 ∨ i % 28 = 18)

def phase (p i : Nat) : Bool := if p = 28 then false else motif (p+i)

theorem period (p t : Nat) : phase p (t+28) = phase p t := by
  simp only [phase, motif, ← Nat.add_assoc, Nat.add_mod_right]

theorem white (t : Nat) : phase 28 t = false := by simp [phase]

private theorem phase14 : ∀ p q : Fin 29,
    (∀ i : Fin 14, phase p i = phase q i) → p = q := by
  decide +kernel

/-- The first fourteen bits suffice to recover both the type and phase. -/
theorem identify {p q : Nat} (hp : p ≤ 28) (hq : q ≤ 28) (a : Nat)
    (h : ∀ i, i < 14 → phase p (a+i) = phase q (a+i)) : p = q := by
  let slide := fun z => if z = 28 then 28 else (z+a)%28
  have bound (z) : slide z ≤ 28 := by unfold slide; split <;> omega
  have eval (z i) : phase (slide z) i = phase z (a+i) := by
    by_cases e : z=28
    · simp [slide,e,white]
    · simp only [slide, ite_eq_right e, phase,
        ite_eq_right (show (z+a)%28 ≠ 28 by omega), motif, Nat.mod_add_mod, Nat.add_assoc]
  have same : slide p = slide q := by
    have eq := phase14 ⟨slide p, by have := bound p; omega⟩
      ⟨slide q, by have := bound q; omega⟩ (by
        intro i
        change phase (slide p) i.val = phase (slide q) i.val
        rw [eval,eval]
        exact h i i.isLt)
    exact congrArg Fin.val eq
  unfold slide at same
  split at same <;> split at same <;> omega

def Family (f : Nat → Bool) := ∃ p, p ≤ 28 ∧ f = phase p

theorem recognition : Identifies Family 14 := by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ a eq
  exact congrArg phase (identify hp hq a (fun i h => eq _ (by omega) (by omega)))

def rightStep (c : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| c.toNat) ^^^ (x ||| (x >>> 1)))

def blocks (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => rightStep true (rightStep true (rightStep true (rightStep false (blocks x k))))

def east (t : Nat) :=
  (blocks 3831238852164722145895867567868019119164153429088206808 t).testBit 0

set_option maxHeartbeats 2000000 in
private theorem read31 : (∀ i : Fin 31, east i = phase 27 i) ∧
    (∀ i : Fin 31, east (18+i.val) = phase 15 (18+i.val)) := by
  decide +kernel

/-- Seventeen consecutive rejected starts. The 31-sample windows at
0 and 18 both match, with a shared block of thirteen readings. -/
theorem driven31 : Switch Family east 28 14 31 0 := by
  have cyc : Cyclic Family 28 := by
    rintro _ ⟨p,_,rfl⟩
    exact period p
  apply switch_of_hits cyc recognition (by decide) (by decide) (by decide)
    (f:=phase 27) (g:=phase 15) ⟨27,by decide,rfl⟩ ⟨15,by decide,rfl⟩
  · intro eq
    have := identify (p:=27) (q:=15) (by decide) (by decide) 0
      (fun i _ => congrFun eq (0+i))
    omega
  · exact fun i _ hi => read31.1 ⟨i,hi⟩
  · intro i lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 18 ≤ i by omega)
    exact read31.2 ⟨j,by omega⟩

end Rule30Submission.Rule30CalendarBreaks

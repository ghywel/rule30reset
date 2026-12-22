import Ruliology.CellularAutomata.Rule30Prize

/-! The verifier lacks Rule30EdgeLocation by Trevor Cappallo and OpenAI Codex.
We use lines 24–295 of the kit at 9673e6d. New proofs begin in Rule30WindowPeriods. -/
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

/-- Period 8 through diagonal 399 from age 501, with 399 ticks of
slack for comparing against all earlier ages. -/
theorem certified_front : Settled 399 8 900 := by
  apply of_return (K:=399) (P:=8) (T:=501)
  decide +kernel
end Rule30Submission.Rule30EdgeLocation


namespace Rule30Submission.Rule30WindowPeriods

open Rule30EdgeLocation Rule30Jen

/-! ## Allow the proposed period to vary with the window -/

/-- A local period. The window includes s and excludes s+w. -/
def Fits {α : Type} (x : Nat → α) (s w p : Nat) : Prop :=
  ∀ i, s ≤ i → i+p < s+w → x i = x (i+p)

private theorem same_on {α : Type} {x : Nat → α} {a b : Nat} (le : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → x i = x (i+1)) : x a = x b := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    exact (ih (by omega) (fun i h k => step i h (by omega))).trans (step b (by omega) (by omega))

/-- Suppose every period p up to Q fails on [a+L−1,B]. Then L consecutive short windows each reject all the
periods, even when a different period may be chosen in each window. -/
theorem moving_periods {α : Type} (x : Nat → α) {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a+L+2*Q ≤ B+3)
    (bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) :
    ∃ s, a ≤ s ∧ s+L+2*Q ≤ B+3 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q → ¬ Fits x j (min (2*Q-2+L) (B+1-j)) p := by
  apply Classical.byContradiction
  intro no
  have find (s : Nat) (u : a ≤ s) (v : s+L+2*Q ≤ B+3) :
      ∃ j p, s ≤ j ∧ j < s+L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (min (2*Q-2+L) (B+1-j)) p := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨s,u,v,fun j h g p r d fit => miss ⟨j,p,h,g,r,d,fit⟩⟩
  obtain ⟨j,p,hj,ju,hp,pq,f⟩ := find a (by omega) room
  have extend (i : Nat) (lo : j ≤ i) (hi : i+p ≤ B) : x i = x (i+p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i+p < j+(2*Q-2+L)
      · exact f i lo (by omega)
      obtain ⟨k,q,l,u,g,h,r⟩ := find (i+p+3-(2*Q+L)) (by omega) (by omega)
      by_cases same : p=q
      · subst q
        exact r i (by omega) (by omega)
      by_cases near : 2*Q-1 ≤ p+q
      · by_cases large : p=Q
        · have along : x (i-q+1) = x i := by
            apply same_on (x:=x) (by omega)
            intro t ht ht'
            have e₁ := ih t (by omega) (by omega) (by omega)
            have e₂ := r (t+1) (by omega) (by omega)
            rw [show t+1+q=t+p by omega] at e₂
            exact e₁.trans e₂.symm
          have e₁ := r (i-q+1) (by omega) (by omega)
          have e₂ := r (i+1) (by omega) (by omega)
          rw [show i-q+1+q=i+1 by omega] at e₁
          rw [show i+1+q=i+p by omega] at e₂
          exact along.symm.trans (e₁.trans e₂)
        · have along : x (i-p) = x (i-1) := by
            apply same_on (x:=x) (by omega)
            intro t ht ht'
            have e₁ := r t (by omega) (by omega)
            have e₂ := ih (t+1) (by omega) (by omega) (by omega)
            rw [show t+1+p=t+q by omega] at e₂
            exact e₁.trans e₂.symm
          have e₁ := ih (i-p) (by omega) (by omega) (by omega)
          have e₂ := r (i-1) (by omega) (by omega)
          rw [show i-p+p=i by omega] at e₁
          rw [show i-1+q=i+p by omega] at e₂
          exact e₁.symm.trans (along.trans e₂)
      have v := ih (i-q) (by omega) (by omega) (by omega)
      have left := r (i-q) (by omega) (by omega)
      have right := r (i-q+p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : q ≤ i)] at left
      rw [show i-q+p+q=i+p by omega] at right
      exact left.symm.trans (v.trans right)
  obtain ⟨i,lo,hi,d⟩ := bad p hp pq
  exact d (extend i (by omega) hi)

/-- The width in moving_periods cannot be reduced for arbitrary binary
streams. Two pulse trains with spacings Q and Q−1 share 2Q−3 samples. -/
theorem moving_periods_sharp {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, L-1 ≤ i ∧ i+p ≤ L+2*Q-2 ∧ x i ≠ x (i+p)) ∧
      ∀ s, ∃ j p, s ≤ j ∧ j < s+L ∧ 0 < p ∧ p ≤ Q ∧ Fits x j (2*Q-3+L) p := by
  let c := L+Q-1
  let x := fun t => if t < c then decide ((c-t)%Q=0) else decide ((t-c)%(Q-1)=0)
  have white (t : Nat) (lo : c-Q < t) (hi : t < c+Q-1) (ne : t ≠ c) : x t = false := by
    unfold x
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
  refine ⟨x, ?_, ?_⟩
  · intro p g u
    by_cases e : p=Q
    · refine ⟨c-1, by omega, by omega, ?_⟩
      rw [white _ (by omega) (by omega) (by omega)]
      simp [x, show ¬ c-1+p<c by omega, show c-1+p-c=Q-1 by omega]
    · refine ⟨c-Q, by omega, by omega, ?_⟩
      rw [white (c-Q+p) (by omega) (by omega) (by omega)]
      simp [x, show c-Q<c by omega, show c-(c-Q)=Q by omega]
  intro s
  by_cases early : s ≤ 1
  · refine ⟨s,Q,by omega,by omega,by omega,by omega,?_⟩
    intro i hi hu
    by_cases e : i+Q < c
    · simp [x,e,show i<c by omega,show c-i=c-(i+Q)+Q by omega,Nat.add_mod_right]
    by_cases h : i+Q=c
    · simp [x,h,show i<c by omega,show c-i=Q by omega]
    rw [white i (by omega) (by omega) (by omega),white (i+Q) (by omega) (by omega) (by omega)]
  · refine ⟨s+L-1,Q-1,by omega,by omega,by omega,by omega,?_⟩
    intro i hi hu
    by_cases e : i<c
    · rw [white i (by omega) (by omega) (by omega),white (i+(Q-1)) (by omega) (by omega) (by omega)]
    simp [x,e,show ¬ i+(Q-1)<c by omega,show i+(Q-1)-c=i-c+(Q-1) by omega,Nat.add_mod_right]

/-- The deadline in moving_periods cannot be reduced. A single pulse at
the last available position B defeats every period, but every earlier
start sees an all-zero window of the required width. -/
theorem moving_deadline_sharp {a Q L B : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (room : a+L+2*Q ≤ B+3) :
    ∃ x : Nat → Bool,
      (∀ p, 0 < p → p ≤ Q →
        ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p)) ∧
      ∀ s, s+L+2*Q < B+3 → Fits x s (2*Q-2+L) 1 := by
  refine ⟨fun t => decide (t=B),?_,?_⟩
  · intro p hp pq
    refine ⟨B-p,by omega,by omega,?_⟩
    simp [show B-p ≠ B by omega,show B-p+p = B by omega]
  · intro s hs i lo hi
    simp [show i ≠ B by omega,show i+1 ≠ B by omega]

/-- A uniform saving in a repeat bound improves the deadline by
the same amount. It suffices to check repeats from a+L−1. -/
theorem observed_run_of_margin {α : Type} (x : Nat → α) {a Q L D : Nat}
    (pos : 2 ≤ Q) (len : 0 < L) (width : D ≤ a+L)
    (margin : ∀ p d, 0 < p → p ≤ Q → 2 ≤ d →
      (∀ k < d, x (a+L-1+k) = x (a+L-1+p+k)) → d+D ≤ a+L-1+p) :
    ∃ s, a ≤ s ∧ s+D ≤ 2*a+L+1 ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits x j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q-D-2
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ x i ≠ x (i+p) := by
    intro p cp dq
    let d := B+1-(a+L-1+p)
    apply Classical.byContradiction
    intro no
    have h := margin p d cp dq (by unfold d B; omega) (by
      intro k hk
      rw [show a+L-1+p+k = a+L-1+k+p by omega]
      exact Classical.byContradiction fun ne =>
        no ⟨_,by omega,by unfold d at hk; omega,ne⟩)
    unfold d B at h
    omega
  obtain ⟨s,h,g,r⟩ := moving_periods x pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-! ## The single seed -/

private theorem observed_miss {j p K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ j+p) (old : S ≤ j+p)
    (cp : 0 < p) :
    ∃ i, j ≤ i ∧ i+p+K < 2*(j+p)+2*P ∧ observed i ≠ observed (i+p) := by
  apply Classical.byContradiction
  intro no
  have rep : ∀ k < j+p+2*P-K, observed (j+p+k) = observed (j+k) := by
    intro k hk
    rw [show j+p+k=j+k+p by omega]
    exact Eq.symm (Classical.byContradiction fun e => no ⟨j+k,by omega,by omega,e⟩)
  have e := repeat_bound hp width cert old (by omega : j < j+p) rep
  omega

/-- Every settling certificate gives a deadline independent of Q. -/
theorem observed_run_of_settled {a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (width : K ≤ a+L) (old : S ≤ a+L)
    (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+K ≤ 2*a+L+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q+2*P-K-3
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ observed i ≠ observed (i+p) := by
    intro p cp dq
    obtain ⟨i,h,g,d⟩ := observed_miss (j:=a+L-1) cert hp (by omega) (by omega) cp
    exact ⟨i,h,by unfold B; omega,d⟩
  obtain ⟨s,h,g,r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

private theorem initial : ∀ j p : Fin 4, 0 < p.val → j.val+p.val < 4 →
    ∃ i : Fin 6, j.val ≤ i.val ∧ i.val+p.val < 2*(j.val+max p.val 2) ∧
      observed i.val ≠ observed (i.val+p.val) := by
  decide +kernel

/-- Starting at any date, including genesis. -/
theorem observed_run_any (a : Nat) {Q L : Nat} (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s ≤ 2*a+L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  let B := 2*a+2*L+2*Q-3
  have cert : Settled 2 1 4 := of_return (T:=2) (by decide)
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧ observed i ≠ observed (i+p) := by
    intro p cp dq
    by_cases early : a+L-1+p < 4
    · obtain ⟨i,h,g,d⟩ := initial ⟨a+L-1,by omega⟩ ⟨p,by omega⟩ cp early
      change i.val+p < 2*(a+L-1+max p 2) at g
      exact ⟨i.val,h,by unfold B; omega,d⟩
    obtain ⟨i,h,g,d⟩ := observed_miss (j:=a+L-1) cert (by decide) (by omega) (by omega) cp
    exact ⟨i,h,by unfold B; omega,d⟩
  obtain ⟨s,h,g,r⟩ := moving_periods observed pos len (by unfold B; omega) bad
  refine ⟨s,h,by unfold B at g; omega,?_⟩
  exact fun j l u p hp pq ok => r j l u p hp pq (fun i a b => ok i a (by omega))

/-! ## The neighbour alone on a finite stretch of white dates -/

private theorem white_period {T r u p n : Nat} (start : T ≤ u) (pos : 0 < r)
    (run : ∀ t, u ≤ t → t < u+r*p+n →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∀ k < n, cell (u+r*p+k) 0 = cell (u+k) 0 := by
  intro k hk
  have same : cell (u+r*p+k) 0 = false ↔ cell (u+k) 0 = false := by
    rw [run _ (by omega) (by omega),run _ (by omega) (by omega)]
    constructor
    · rintro ⟨j,hj⟩
      have g : p ≤ j := Nat.le_of_mul_le_mul_left (by omega : r*p ≤ r*j) pos
      exact ⟨j-p,by rw [Nat.mul_sub]; omega⟩
    · rintro ⟨j,hj⟩
      exact ⟨j+p,by rw [Nat.mul_add]; omega⟩
  cases f : cell (u+r*p+k) 0 <;> cases g : cell (u+k) 0 <;> simp [f,g] at same ⊢

/-- A common input for a finite certificate or an eventual repeat bound.
Centre agreement exposes a white date when the eastern readings differ. -/
def Witness (K P S : Nat) : Prop :=
  ∀ u v : Nat, K ≤ v → S ≤ v → u < v →
    (∀ k < v-K+2*P, cell (v+k) 0 = cell (u+k) 0) →
    ∃ k, k+1 < v-K+2*P ∧ cell (u+k) 0 = false ∧ cell (v+k) 1 ≠ cell (u+k) 1

private theorem sample_miss {T r j p K P S : Nat} (witness : Witness K P S)
    (stride : 0 < r) (lag : 0 < p)
    (width : K ≤ T+r*j+r*p) (old : S ≤ T+r*j+r*p)
    (run : ∀ t, T+r*j ≤ t → t+K+1 ≤ 2*(T+r*j+r*p)+2*P →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ i, j ≤ i ∧ T+r*(i+p)+K+2 ≤ 2*(T+r*j+r*p)+2*P ∧
      cell (T+r*i) 1 ≠ cell (T+r*(i+p)) 1 := by
  let u := T+r*j
  have inc := Nat.mul_pos stride lag
  have lead : T ≤ u := by unfold u; omega
  have h : ∀ k < u+r*p-K+2*P, cell (u+r*p+k) 0 = cell (u+k) 0 := by
    intro k hk
    exact white_period (n:=u+r*p-K+2*P) lead stride
      (fun t a b => run _ a (by unfold u at b; omega)) k hk
  obtain ⟨k,lim,w,ne⟩ := witness u (u+r*p) width old (by omega) h
  obtain ⟨i,e⟩ := (run (u+k) (by unfold u; omega)
    (by unfold u at *; omega)).mp w
  have f : u+r*p+k = T+r*(i+p) := by rw [Nat.mul_add]; omega
  exact ⟨i,Nat.le_of_mul_le_mul_left (by unfold u at e; omega : r*j ≤ r*i) stride,
    by unfold u at *; omega, by rw [← e, ← f]; exact Ne.symm ne⟩

/-- Suppose a finite centre interval is white precisely on the
dates T+r*k. On that interval, sample the east neighbour at those dates.
The last of L consecutive rejecting starts has a bound independent of Q.
The interval includes all samples of all L windows. -/
theorem eastern_run_of_witness {T r a Q L K P S : Nat}
    (witness : Witness K P S) (hp : 0 < P) (stride : 0 < r)
    (width : K ≤ T+r*(a+L)) (old : S ≤ T+r*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+r*a ≤ t → t+K+1 ≤ 2*(T+r*(a+L-1)+r*Q)+2*P+r*(L-1) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+K+2 ≤ 2*(T+r*(a+L))+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+r*k) 1) j (2*Q-2+L) p := by
  let u := T+r*(a+L-1)
  have e : u+r = T+r*(a+L) := by
    unfold u
    rw [Nat.add_assoc,← Nat.mul_succ,show (a+L-1).succ = a+L by omega]
  have start := Nat.mul_le_mul_left r (by omega : a ≤ a+L-1)
  let B := (2*(u+r*Q)+2*P-K-2-T)/r
  have bad : ∀ p, 0 < p → p ≤ Q →
      ∃ i, a+L-1 ≤ i ∧ i+p ≤ B ∧
        cell (T+r*i) 1 ≠ cell (T+r*(i+p)) 1 := by
    intro p cp dq
    have low : r ≤ r*p := by simpa using Nat.mul_le_mul_left r cp
    have high := Nat.mul_le_mul_left r dq
    obtain ⟨i,l,g,b⟩ := sample_miss (T:=T) (j:=a+L-1) witness stride cp
      (by unfold u at e; omega) (by unfold u at e; omega)
      (fun t h g => run _ (by omega) (by omega))
    refine ⟨i,l,(Nat.le_div_iff_mul_le stride).mpr ?_,b⟩
    rw [Nat.mul_comm]
    unfold u
    omega
  have room : a+L+2*Q ≤ B+3 := by
    suffices a+L+2*Q-3 ≤ B by omega
    apply (Nat.le_div_iff_mul_le stride).mpr
    rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm r 2,Nat.mul_succ r 2]
    omega
  obtain ⟨s,h,g,m⟩ := moving_periods (fun k => cell (T+r*k) 1) pos len room bad
  have b := Nat.mul_le_mul_left r g
  rw [Nat.mul_add,Nat.mul_left_comm r 2,Nat.mul_add r B] at b
  have v : r*B ≤ 2*(u+r*Q)+2*P-K-2-T := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  refine ⟨s,h,?_,fun j l z p hp pq ok =>
    m j l z p hp pq (fun i a b => ok i a (by omega))⟩
  rw [Nat.mul_sub,Nat.mul_one]
  rw [Nat.mul_succ r 2] at b
  have high : r ≤ r*Q := by simpa using Nat.mul_le_mul_left r (by omega : 1 ≤ Q)
  omega

/-- Every settling certificate supplies an eastern deadline. -/
theorem eastern_run_of_settled {T r a Q L K P S : Nat}
    (cert : Settled K P S) (hp : 0 < P) (stride : 0 < r)
    (width : K ≤ T+r*(a+L)) (old : S ≤ T+r*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+r*a ≤ t → t+K+1 ≤ 2*(T+r*(a+L-1)+r*Q)+2*P+r*(L-1) →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+r*k)) :
    ∃ s, a ≤ s ∧ T+r*(s+L-1)+K+2 ≤ 2*(T+r*(a+L))+2*P ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+r*k) 1) j (2*Q-2+L) p := by
  refine eastern_run_of_witness (T:=T) (P:=P) ?_ hp stride width old pos len run
  intro u v wk ov lt eq
  obtain ⟨k,lim,_,w,ne,_⟩ := white_witness (u:=u) (s:=v)
    hp wk (settled_later cert ov) lt eq
  exact ⟨k,lim,w,ne⟩

/-! ## Sharp deadline and numerical examples -/

/-- At a=0, L=1 and Q=3 the first rejecting start cannot be earlier than 2a+L. -/
theorem initial_sharp : Fits observed 0 5 3 := by
  intro i _ hi
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> decide

/-- The settling certificate at width 399 saves 383 ticks. -/
theorem observed_run {a Q L : Nat} (old : 900 ≤ a+L) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+383 ≤ 2*a+L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  obtain ⟨s,h,g,r⟩ := observed_run_of_settled (a:=a) certified_front (by decide) (by omega) old pos len
  exact ⟨s,h,by omega,r⟩

/-- A finite 0111 stretch suffices to test just the east neighbour on the white dates. -/
theorem eastern_run {T a Q L : Nat} (old : 900 ≤ T+4*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+4*a ≤ t → t+396 ≤ 2*(T+4*a)+12*L+8*Q →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ s ∧ T+4*(s+L-1)+385 ≤ 2*(T+4*a)+8*L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+4*k) 1) j (2*Q-2+L) p := by
  obtain ⟨s,h,g,m⟩ := eastern_run_of_settled (T:=T) (r:=4) (a:=a)
    certified_front (by decide) (by decide) (by omega) old pos len
    (fun t lo hi => run t lo (by omega))
  exact ⟨s,h,by omega,m⟩

end Rule30Submission.Rule30WindowPeriods

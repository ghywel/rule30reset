module
public import WhiteMasks

/-! The same pair of dates observed at two white diagonals. No new clock
loss required at the second divider. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30FirstLossBounds Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30ZeroBoundaryLanes (testBit_pack)
open Rule30RootedWhiteReturns (Column)
set_option autoImplicit false

variable {d : Nat → Column} {a b c s t h k e i : Nat}

/-- First unequal input at a white, with time measured from the two chosen dates. -/
def Arrival (d : Nat → Column) (b s t h : Nat) : Prop :=
  Same (source d b s) (source d b t) h ∧ source d b s h ≠ source d b t h

def Quiet (d : Nat → Column) (b c s t : Nat) : Prop :=
  ∀ j, b ≤ j → j ≤ c → d j s = d j t

/-- Detect the pulse by comparing whether the two children changed their agreement. -/
def east (d : Nat → Column) (b s t i : Nat) : Bool :=
  xor (d (b+1) (s+i)) (d (b+1) (t+i))

theorem toggle (hd : Recurrence d) (wb : White d b) (pos : 0 < b) (s t i : Nat) :
    east d b s t (i+1) = xor (east d b s t i) (pulse (source d b s) (source d b t) i) := by
  have f (j) : d (b+1) (j+1) = xor (d (b-1) j) (d (b+1) j) := by
    have eq := hd.2.2 (b-1) j
    rw [show b-1+1=b by omega, show b-1+2=b+1 by omega,wb] at eq
    simpa using eq
  simp only [east,pulse,source,←Nat.add_assoc,f]
  cases d (b-1) (s+i) <;> cases d (b+1) (s+i) <;>
    cases d (b-1) (t+i) <;> cases d (b+1) (t+i) <;> rfl

private theorem earliest {x y : Bits} {n : Nat} (h : ¬ Same x y n) :
    ∃ i, i < n ∧ Same x y i ∧ x i ≠ y i := by
  induction n with
  | zero => exact (h (fun i hi => by omega)).elim
  | succ n ih =>
    by_cases le : Same x y n
    · refine ⟨n,by omega,le,?_⟩
      intro eq
      apply h
      intro i hi
      by_cases g : i=n
      · rw [g,eq]
      · exact le i (by omega)
    obtain ⟨j,l,u,v⟩ := ih le
    exact ⟨j,by omega,u,v⟩

theorem reaches (hd : Recurrence d) (wb : White d b) (lt : i < b)
    (ne : d i s ≠ d i t) : ∃ h, 2*h+1 ≤ b-i ∧ Arrival d b s t h := by
  have diff : ¬ Same (source d b s) (source d b t) ((b-i+1)/2) := by
    intro u
    have eq := row_eq u (b-i) (by omega)
    rw [read_source hd wb _ _ (by omega),read_source hd wb _ _ (by omega),
      show b-(b-i)=i by omega] at eq
    exact ne eq
  obtain ⟨j,hj,eq,neq⟩ := earliest diff
  exact ⟨j,by omega,eq,neq⟩

theorem nearest (hd : Recurrence d) (wb : White d b) (fit : 2*h+1 ≤ b)
    (u : Arrival d b s t h) :
    d (b-(2*h+1)) s ≠ d (b-(2*h+1)) t ∧ Quiet d (b-2*h) b s t := by
  constructor
  · rw [←read_source hd wb _ _ fit,←read_source hd wb _ _ fit,
        row,row,(backPolys_spec h).2.2.2,(backPolys_spec h).2.2.2,Nat.zero_add]
    have same : win (source d b s) h 0 = win (source d b t) h 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [win,win,testBit_pack,testBit_pack,Nat.zero_add]
      by_cases jh : j < h
      · rw [u.1 j jh]
      · simp [jh]
    rw [same]
    intro eq
    apply u.2
    exact Bool.xor_left_inj.mp eq
  · intro j lo hi
    have eq := row_eq u.1 (b-j) (by omega)
    rw [read_source hd wb _ _ (by omega),read_source hd wb _ _ (by omega),
        show b-(b-j)=j by omega] at eq
    exact eq

/-- An even gap can copy the previous delay plus half the gap, exactly
when there is no spatial difference in the gap. Otherwise the new
difference is strictly inside the gap. An odd gap has only the second option. -/
theorem across (hd : Recurrence d) (wb : White d b) (wc : White d c) (bc : b < c)
    (lt : i < b) (ne : d i s ≠ d i t) :
    ∃ h k, Arrival d b s t h ∧ Arrival d c s t k ∧
      ((Quiet d b c s t ∧ 2*k=2*h+(c-b)) ∨
       (¬Quiet d b c s t ∧ 2*k+1 < c-b ∧ d (c-(2*k+1)) s ≠ d (c-(2*k+1)) t)) := by
  obtain ⟨h,hb,ah⟩ := reaches hd wb lt ne
  obtain ⟨k,kc,ak⟩ := reaches hd wc (Nat.lt_trans lt bc) ne
  obtain ⟨x,u⟩ := nearest hd wb (by omega) ah
  obtain ⟨y,v⟩ := nearest hd wc (by omega) ak
  refine ⟨h,k,ah,ak,?_⟩
  by_cases mid : b < c-(2*k+1)
  · exact .inr ⟨fun q => y (q _ (by omega) (by omega)),by omega,y⟩
  left
  have below : c-(2*k+1)<b := by
    by_cases eq : c-(2*k+1)=b
    · rw [eq,wb,wb] at y; contradiction
    omega
  have eq : c-(2*k+1)=b-(2*h+1) := by
    apply Classical.byContradiction
    intro neq
    by_cases le : c-(2*k+1)<b-(2*h+1)
    · exact x (v _ (by omega) (by omega))
    · exact y (u _ (by omega) (by omega))
  exact ⟨fun j lo hi => v j (by omega) hi,by omega⟩

/-- A distinction to the west of b makes the child change sometime,
so the second child is black on the entire recurrent strip. -/
theorem geometry (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t) :
    b+5 ≤ c ∧ ∀ r, d (b+2) r = true := by
  obtain ⟨h,_,_,diff⟩ := reaches hd wb lt ne
  have someBit : ∃ r, d (b-1) r = true := by
    unfold source at diff
    cases u : d (b-1) (s+h)
    · exact ⟨t+h,by cases v : d (b-1) (t+h) <;> simp [u,v] at diff ⊢⟩
    · exact ⟨s+h,u⟩
  obtain ⟨r,v⟩ := someBit
  have step := hd.2.2 (b-1) r
  rw [show b-1+1=b by omega,show b-1+2=b+1 by omega,v,wb] at step
  have moves : d (b+1) r ≠ d (b+1) (r+1) := by
    rw [step]; cases d (b+1) r <;> decide
  have black : ∀ u, d (b+2) u = true := by
    have f (u) : d (b+2) (u+1) = (d (b+1) u || d (b+2) u) := by
      rw [hd.2.2 b u,wb]; simp
    have stays (n) : d (b+2) (r+2+n) = true := by
      induction n with
      | zero =>
        rw [Nat.add_zero,f,f];revert moves
        cases d (b+1) r <;> cases d (b+1) (r+1) <;> cases d (b+2) r <;> decide
      | succ n ih => rw [←Nat.add_assoc,f,ih,Bool.or_true]
    obtain ⟨p,pos,P⟩ := clocks (b+2)
    intro u
    have ge : r+2 ≤ (r+2)*p := by simpa using Nat.mul_le_mul_left (r+2) pos
    rw [←period_mul (P (b+2) (Nat.le_refl _)) (r+2) u (Nat.zero_le u)]
    exact (show r+2+(u+(r+2)*p-(r+2))=u+(r+2)*p by omega) ▸ stays (u+(r+2)*p-(r+2))
  have third (u) : d (b+3) (u+1) = !(d (b+1) u) := by
    rw [hd.2.2 (b+1) u, black];simp
  refine ⟨?_,black⟩
  by_cases h1 : c=b+1
  · subst c; rw [wc,wc] at moves; contradiction
  by_cases h2 : c=b+2
  · subst c; have l := wc r; rw [black] at l; contradiction
  have thirdDiff : d (b+3) (r+1) ≠ d (b+3) (r+1+1) := by rw [third,third];simpa using moves
  by_cases h3 : c=b+3
  · subst c; rw [wc,wc] at thirdDiff; contradiction
  by_cases h4 : c=b+4
  · subst c
    have fixed (u) : d (b+3) u = true := by
      have H := hd.2.2 (b+2) u
      rw [black,wc,wc] at H
      simpa using H.symm
    rw [fixed,fixed] at thirdDiff; contradiction
  omega

theorem second_hold (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t)
    (ms : ¬Catch d b c s) (mt : ¬Catch d b c t) :
    ∃ j, j < (c-b-1)/2 ∧ source d c s j = source d c t j := by
  obtain ⟨gap,black⟩ := geometry hd clocks wb wc bc lt ne
  let n := (c-b-1)/2
  have room : b+2*n ≤ c := by unfold n; omega
  apply Classical.byContradiction
  intro bad
  have differ (j) (hj : j < n) : source d c s j ≠ source d c t j :=
    fun eq => bad ⟨j,hj,eq⟩
  obtain ⟨f,_⟩ := flat_of_pulses (n:=n) (miss_dry hd wc room ms)
    (miss_dry hd wc room mt) (Nat.le_refl n) differ
  have z := blank f (c-(b+2)) (by omega) (by unfold n; omega)
  rw [read_source hd wc _ _ (by omega),show c-(c-(b+2))=b+2 by omega,black] at z
  contradiction

/-- In an odd gap the next disagreement arrives strictly earlier than
the last possible place for an agreement. This part needs no missed reset. -/
theorem odd_pulse (hd : Recurrence d) (clocks : PrefixClocks d)
    (wb : White d b) (wc : White d c) (bc : b < c) (lt : i < b) (ne : d i s ≠ d i t)
    (odd : (c-b)%2=1) : ∃ k, k < (c-b-3)/2 ∧ Arrival d c s t k := by
  obtain ⟨_,black⟩ := geometry hd clocks wb wc bc lt ne
  obtain ⟨h,k,_,arr,choice⟩ := across hd wb wc bc lt ne
  rcases choice with ⟨_,eq⟩ | ⟨_,le,y⟩
  · omega
  have z : c-(2*k+1) ≠ b+2 := by
    intro v; rw [v,black,black] at y; contradiction
  exact ⟨k,by omega,arr⟩

/-- On the same two dates after a first loss, the next odd interval
either catches one or shows both pulse types. No first loss at b required. -/
theorem next_odd (hd : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a e) (ab : NextWhite d a b) (bc : NextWhite d b c)
    (odd : (c-b)%2=1) (s : Nat) :
    Catch d b c s ∨ Catch d b c (s+2^e) ∨
    (∃ k, k < (c-b-3)/2 ∧ Arrival d c s (s+2^e) k) ∧
    (∃ j, j < (c-b-1)/2 ∧ source d c s j = source d c (s+2^e) j) := by
  have ne : d (a+1) s ≠ d (a+1) (s+2^e) := by
    rw [loss.flip];cases d (a+1) s <;> decide
  have lt : a+1<b := by
    have room := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1
    omega
  by_cases x : Catch d b c s
  · exact .inl x
  by_cases y : Catch d b c (s+2^e)
  · exact .inr (.inl y)
  exact .inr (.inr ⟨odd_pulse hd clocks ab.2.1 bc.2.1 bc.1 lt ne odd,
      second_hold hd clocks ab.2.1 bc.2.1 bc.1 lt ne x y⟩)
end Ruliology.CellularAutomata.Rule30WhiteMasks

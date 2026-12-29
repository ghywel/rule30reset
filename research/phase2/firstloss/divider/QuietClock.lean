module
public import Merge

/-! A bound on the only branch which can inherit the incoming delay. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteMasks
open Rule30FirstLossBounds Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30RootedWhiteReturns (Column)
set_option autoImplicit false
variable {d : Nat → Column} {a b c s e n p L : Nat}

/-- Agreement with a P-shift through L−P letters closes a 2P or 4P clock. -/
theorem overlap (x : Bits) (pos : 0 < p) (size : L=2*p ∨ L=4*p)
    (cyc : ∀ i, x (i+L)=x i) (same : ∀ i, i+p<L → x i=x (i+p)) :
    ∀ i, x i = x (i+p) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i+p<L
    · exact same i early
    by_cases late : L ≤ i
    · have h := ih (i-L) (by omega)
      exact (show x i=x (i-L) from by rw [←cyc (i-L),Nat.sub_add_cancel late]).trans
        (h.trans (by rw [←cyc (i-L+p),show i-L+p+L=i+p by omega]))
    have last := cyc (i+p-L)
    rw [show i+p-L+L=i+p by omega] at last
    rcases size with eq|eq
    · rw [last,show i+p-L=i-p by omega,same (i-p) (by omega),show i-p+p=i by omega]
    · rw [last,show i+p-L=i-3*p by omega,
        same (i-3*p) (by omega),show i-3*p+p=i-2*p by omega,
        same (i-2*p) (by omega),show i-2*p+p=i-p by omega,
        same (i-p) (by omega),show i-p+p=i by omega]

theorem short_silence (hd : Recurrence d) (loss : FirstLoss d a e)
    (wc : White d c) (room : a+1 < c) (size : L=2*2^e ∨ L=4*2^e)
    (cyc : PeriodFrom (d (c-1)) 0 L)
    (silence : Same (source d c s) (source d c (s+2^e)) n) :
    n+2^e < L := by
  apply Classical.byContradiction
  intro large
  have tr (i) : source d c (s+2^e) i = source d c s (i+2^e) := by
    unfold source; rw [show s+2^e+i=s+(i+2^e) by omega]
  have per (i) : source d c s (i+L)=source d c s i := by
    unfold source;rw [←Nat.add_assoc,cyc _ (by omega)]
  have full := overlap _ (Nat.two_pow_pos e) size per
    (fun i hi => (silence i (by omega)).trans (tr i))
  have same : Same (source d c s) (source d c (s+2^e)) c :=
    fun i _ => (full i).trans (tr i).symm
  have eq := row_eq same (c-(a+1)) (by omega)
  rw [read_source hd wc _ _ (by omega),read_source hd wc _ _ (by omega),
    show c-(c-(a+1))=a+1 by omega,loss.flip] at eq
  cases h : d (a+1) s <;> simp [h] at eq

theorem next_clock (hd : Recurrence d) (clocks : PrefixClocks d) (loss : FirstLoss d a e)
    (ab : NextWhite d a b) (bc : NextWhite d b c) :
    PeriodFrom (d (c-1)) 0 (4*2^e) := by
  let p := 2^e
  have pos := ab.1
  have q (u) : d (b-1) (u+2*p)=d (b-1) u := by
    simpa only [source,Nat.zero_add] using (loss_clock hd clocks loss ab 0).1 u
  let x := d (b+1)
  have step (u) : x (u+1) = xor (d (b-1) u) (x u) := by
    have g := hd.2.2 (b-1) u
    rw [show b-1+1=b by omega,show b-1+2=b+1 by omega,ab.2.1] at g
    simpa [x] using g
  have invariant (u) : xor (x (u+2*p)) (x u) = xor (x (2*p)) (x 0) := by
    induction u with
    | zero => rw [Nat.zero_add]
    | succ u ih =>
      rw [show u+1+2*p=u+2*p+1 by omega,step,step u,q,←ih]
      cases d (b-1) u <;> cases x (u+2*p) <;> cases x u <;> rfl
  have per : PeriodFrom x 0 (4*p) := by
    intro u _
    have z := (invariant (u+2*p)).trans (invariant u).symm
    rw [show u+4*p=u+2*p+2*p by omega]
    revert z; cases x (u+2*p+2*p) <;> cases x (u+2*p) <;> cases x u <;> decide
  have cb := bc.1
  exact Rule30DoublingLanes.period_between_whites hd clocks ab.2.1 per bc _ (by omega) (by omega)

/-- How many consecutive comparisons can be quiet, including the first?
The first comparison consumes half the spatial width, every further one
uses an additional tick of the available clock. -/
theorem quiet_run (hd : Recurrence d) (clocks : PrefixClocks d) (loss : FirstLoss d a e)
    (ab : NextWhite d a b) (bc : NextWhite d b c)
    (size : L=2*2^e ∨ L=4*2^e) (cyc : PeriodFrom (d (c-1)) 0 L)
    (quiet : ∀ j, j ≤ n → Quiet d b c (s+j) (s+j+2^e)) :
    (c-b)/2+n+2^e < L := by
  have hab := ab.1
  have hbc := bc.1
  have full (u) : d (a+1) u ≠ d (a+1) (u+2^e) := by
    rw [loss.flip];cases d (a+1) u <;> decide
  have sep : a+1<b := by
    by_cases eq : a+1=b
    · have v := full 0;rw [eq,ab.2.1,ab.2.1] at v;contradiction
    omega
  have g := (geometry hd clocks ab.2.1 bc.2.1 hbc sep (full 0)).1
  apply short_silence (s:=s) hd loss bc.2.1 (by omega) size cyc
  intro i hi
  let j := min n i
  have low : j ≤ n := by unfold j;omega
  have val := (quiet_iff hd ab.2.1 bc.2.1 hbc _ _).mp (quiet j low) (i-j)
    (by unfold j; omega)
  unfold source at val ⊢
  rwa [show s+j+(i-j)=s+i by unfold j; omega,
      show s+j+2^e+(i-j)=s+2^e+i by unfold j;omega] at val

/-- If a quiet comparison does not yield a shared reset, it costs one
further tick. Shift once around a prefix clock to include date zero. -/
theorem quiet_price (hd : Recurrence d) (clocks : PrefixClocks d) (loss : FirstLoss d a e)
    (ab : NextWhite d a b) (bc : NextWhite d b c)
    (size : L=2*2^e ∨ L=4*2^e) (cyc : PeriodFrom (d (c-1)) 0 L)
    (quiet : Quiet d b c s (s+2^e))
    (miss : ¬ (Catch d (b+4) c s ∧ Catch d (b+4) c (s+2^e))) :
    (c-b)%2=0 ∧ c-b+4+2*2^e ≤ 2*L := by
  have ne (u) : d (a+1) u ≠ d (a+1) (u+2^e) := by
    rw [loss.flip];cases d (a+1) u <;> decide
  have sep : a+1<b := by
    have h := (firstLoss_cascade_and_immediate_catch hd clocks loss ab).2.2.1
    omega
  obtain ⟨h,k,_,_,choice⟩ := across hd ab.2.1 bc.2.1 bc.1 sep (ne s)
  have even : (c-b)%2=0 := by
    rcases choice with ⟨_,eq⟩|⟨bad,_⟩
    · omega
    · contradiction
  obtain ⟨p,pos,H⟩ := clocks c
  have shifted : Quiet d b c (s+p) (s+p+2^e) := by
    intro j l r
    rw [show s+p+2^e=s+2^e+p by omega,H j r _ (by omega),H j r _ (by omega)]
    exact quiet j l r
  have pull (u) : Catch d (b+4) c (u+p) → Catch d (b+4) c u := by
    rintro ⟨j,n,lo,hi,hr,x,y,z⟩
    refine ⟨j,n,lo,hi,hr,?_,?_,?_⟩
    · exact (H _ (by omega) u (by omega)).symm.trans x
    · intro i hi'; exact (H _ (by omega) u (by omega)).symm.trans (y i hi')
    · exact (H _ hi u (by omega)).symm.trans z
  have prev : Quiet d b c (s+p-1) (s+p-1+2^e) := by
    apply Classical.byContradiction
    intro bad
    have next : Quiet d b c (s+p-1+1) (s+p-1+2^e+1) := by
      rw [show s+p-1+2^e+1=s+p+2^e by omega,show s+p-1+1=s+p by omega]
      exact shifted
    obtain ⟨w,n,lo,hi,_,_,r,r'⟩ := first_quiet hd clocks ab.2.1 bc.2.1 bc.1 sep (ne _) next bad
    rw [show s+p-1+1=s+p by omega] at r
    rw [show s+p-1+2^e+1=s+2^e+p by omega] at r'
    exact miss ⟨pull s ⟨w+1,n,by omega,hi,r⟩,pull _ ⟨w+1,n,by omega,hi,r'⟩⟩
  have price := quiet_run (s:=s+p-1) (n:=1) hd clocks loss ab bc size cyc (by
    intro j hj
    by_cases zero : j=0
    · subst j;exact prev
    · rw [show s+p-1+j=s+p by omega];exact shifted)
  exact ⟨even,by omega⟩

theorem quiet_bound (hd : Recurrence d) (clocks : PrefixClocks d) (loss : FirstLoss d a e)
    (ab : NextWhite d a b) (bc : NextWhite d b c)
    (quiet : Quiet d b c s (s+2^e))
    (miss : ¬ (Catch d (b+4) c s ∧ Catch d (b+4) c (s+2^e))) :
    (c-b)%2=0 ∧ c-b+4 ≤ 6*2^e ∧
    (PeriodFrom (d (b+1)) 0 (2*2^e) → c-b+4 ≤ 2*2^e) := by
  obtain ⟨even,cap⟩ := quiet_price hd clocks loss ab bc (Or.inr rfl)
    (next_clock hd clocks loss ab bc) quiet miss
  refine ⟨even,by omega,?_⟩
  intro small
  have h := bc.1
  have per := Rule30DoublingLanes.period_between_whites hd clocks ab.2.1 small bc (c-1)
    (by omega) (by omega)
  have bound := (quiet_price hd clocks loss ab bc (Or.inl rfl) per quiet miss).2
  omega
end Ruliology.CellularAutomata.Rule30WhiteMasks

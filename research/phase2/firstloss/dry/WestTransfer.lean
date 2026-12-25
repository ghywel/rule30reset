import Ruliology.CellularAutomata.Rule30ResetDensity
import Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition
import Ruliology.CellularAutomata.Rule30RelaxedWindows

/-! Transfer any finite list of simultaneous short-reset exclusions from the
right frame to pointed recurrent strips. The witness stream can depend on
the time horizon. In particular this does not identify two infinite orbits. -/
namespace Ruliology.CellularAutomata.Rule30WestTransfer

open Rule30RootedWhiteReturns (Column)
open Rule30ResetDensity
open Rule30RayEntropyAndDryCollapse (Periodic pigeonhole_bounded)
open Rule30LeftUnbounded (code code_lt code_inj)
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open Rule30HorizontalVocabulary.ParityBarrier (evolve)
open Rule30DrivenEdgeRepetition (PointsLeft recurrent_edge_no_periodic_tail)
set_option maxHeartbeats 1500000

private theorem multiple {x : Row} {a p : Nat}
    (h : ∀ i ≥ a, x (i+p) = x i) (i : Nat) (hi : a ≤ i) (n : Nat) :
    x (i+n*p) = x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega),ih]

private theorem backward {x y : Row} (h : Step x y) (hy : Periodic y) : Periodic x := by
  obtain ⟨n,p,hp,H⟩ := hy
  let pack (i : Nat) := code (fun k => x (n+i*p+k)) 2
  obtain ⟨a,_,b,lt,_,eq⟩ := pigeonhole_bounded pack 0 (2^2) (fun _ _ => code_lt _ _)
  have e := code_inj (fun k => x (n+b*p+k)) (fun k => x (n+a*p+k)) 2 eq
  have pair (k : Nat) :
      x (n+b*p+k)=x (n+a*p+k) ∧ x (n+b*p+k+1)=x (n+a*p+k+1) := by
    induction k with
    | zero => exact ⟨e 0 (by decide), e 1 (by decide)⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have z : y (n+b*p+k+2) = y (n+a*p+k+2) := by
        rw [show n+b*p+k+2=n+k+2+b*p by omega,
            show n+a*p+k+2=n+k+2+a*p by omega, multiple H _ (by omega),multiple H _ (by omega)]
      rw [h,h,ih.2,ih.1] at z
      cases u : (x (n+a*p+k+1) || x (n+a*p+k)) <;> simpa [u,Nat.add_assoc] using z
  have gt := Nat.mul_lt_mul_of_pos_right lt hp
  refine ⟨n+a*p,b*p-a*p,by omega,fun i hi => ?_⟩
  have z := (pair (i-(n+a*p))).1
  rwa [show n+b*p+(i-(n+a*p))=i+(b*p-a*p) by omega, show n+a*p+(i-(n+a*p))=i by omega] at z

private theorem bound {P : Nat → Nat → Prop} (m : Nat)
    (h : ∀ j < m, ∃ k, P j k) : ∃ B, ∀ j < m, ∃ k ≤ B, P j k := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨B,u⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨k,v⟩ := h m (by omega)
    refine ⟨B+k, fun j hj => ?_⟩
    by_cases e : j=m
    · subst j; exact ⟨k,by omega,v⟩
    obtain ⟨l,a,b⟩ := u j (by omega)
    exact ⟨l,by omega,b⟩

/-- A context occurs three times beyond L, with different letters just
before the latter two copies. Force all short periods to fail before the
last repetition, then slide that repetition back to the first disagreement. -/
private theorem fork (x : Row) (hx : ¬ Periodic x) (L w : Nat) :
    ∃ a m n : Nat, L ≤ a ∧ 0 < m ∧ 0 < n ∧ x (a+m-1) ≠ x (a+n-1) ∧
    (∀ k < w, x (a+m+k) = x (a+k)) ∧ (∀ k < w, x (a+n+k) = x (a+k)) := by
  classical
  let f (i : Nat) := code (fun k => x (i+k)) w
  let B := 2^w
  obtain ⟨r,hr⟩ := bound (P:=fun j k => L ≤ k ∧ ((∃ i ≥ L, f i = j) → f k = j)) B (by
    intro j _
    by_cases H : ∃ i ≥ L, f i = j
    · obtain ⟨i,l,q⟩ := H; exact ⟨i,l,fun _ => q⟩
    · exact ⟨L,Nat.le_refl _,fun v => False.elim (H v)⟩)
  obtain ⟨R,hR⟩ := bound (P:=fun j k => r < k ∧ x (k+(j+1)) ≠ x k) B (by
    intro j _
    apply Classical.byContradiction
    intro no
    exact hx ⟨r+1,j+1,by omega,fun i hi => Classical.byContradiction (fun h => no ⟨i,hi,h⟩)⟩)
  obtain ⟨i,hi,j,hj,hb,eq⟩ := pigeonhole_bounded f (R+L+1) B (fun _ _ => code_lt _ _)
  obtain ⟨k,hk,low,diff⟩ := hR (j-i-1) (by omega)
  have split : ∃ u, r < u ∧ x (u+(j-i)) ≠ x u ∧
      ∀ d < w, x (u+1+(j-i)+d) = x (u+1+d) := by
    have far := code_inj (fun d => x (j+d)) (fun d => x (i+d)) w eq
    have seek (v : Nat) (hv : v ≤ i) (l : Nat) (hl : l+v=i)
        (h : ∀ d < w, x (l+(j-i)+d) = x (l+d)) (large : k < l) :
        ∃ u, r < u ∧ x (u+(j-i)) ≠ x u ∧
          ∀ d < w, x (u+1+(j-i)+d) = x (u+1+d) := by
      induction l using Nat.strongRecOn generalizing v with
      | ind l ih =>
        by_cases z : x (l-1+(j-i)) = x (l-1)
        · have kl : k < l-1 := by
            by_cases e : k = l-1
            · rw [show j-i-1+1=j-i by omega,e] at diff
              exact False.elim (diff z)
            omega
          refine ih (l-1) (by omega) (v+1) (by omega) (by omega) ?_ kl
          intro d hd
          cases d with
          | zero => exact z
          | succ d =>
            rw [show l-1+(j-i)+(d+1)=l+(j-i)+d by omega,show l-1+(d+1)=l+d by omega]
            exact h d (by omega)
        · exact ⟨l-1,by omega,z,by rw [show l-1+1=l by omega]; exact h⟩
    apply seek 0 (by omega) i (by omega) _ (by omega)
    rw [show i+(j-i)=j by omega]
    exact far
  obtain ⟨u,hu,ne,hh⟩ := split
  have rL : L ≤ r := by
    obtain ⟨_,h1,h2,_⟩ := hr (f L) (code_lt _ _)
    omega
  obtain ⟨a,ar,la,ha⟩ := hr (f (u+1)) (code_lt _ _)
  have right := code_inj (fun d => x (a+d)) (fun d => x (u+1+d)) w
    (ha ⟨u+1,by omega,rfl⟩)
  refine ⟨a,u+1+(j-i)-a,u+1-a,la,by omega,by omega,?_⟩
  rw [show a+(u+1+(j-i)-a)=u+1+(j-i) by omega,show a+(u+1-a)=u+1 by omega,
    show u+1+(j-i)-1=u+(j-i) by omega,Nat.add_sub_cancel]
  exact ⟨ne,fun d hd => (hh d hd).trans (right d hd).symm,fun d hd => (right d hd).symm⟩

private theorem roll {i m : Nat} (h : 0 < m) :
    ((i+1)%m=0 ∧ i%m+1=m) ∨ ((i+1)%m=i%m+1 ∧ (i+1)/m=i/m) := by
  have lo := Nat.mod_lt i h
  have z : (i+1)%m = (i%m+1)%m := by
    rw [Nat.add_mod i 1 m, Nat.add_mod (i%m) 1 m, Nat.mod_mod]
  by_cases full : i%m+1=m
  · left; rw [z,full,Nat.mod_self]; exact ⟨rfl,rfl⟩
  have a := Nat.div_add_mod i m
  rw [Nat.mul_comm] at a
  right
  refine ⟨z.trans (Nat.mod_eq_of_lt (by omega)), Nat.div_eq_of_lt_le (by omega) ?_⟩
  rw [Nat.succ_mul]; omega

/-- Read a tail backwards in bounded pieces. For any fixed window length,
one can retain every local constraint and keep the new sequence aperiodic. -/
theorem reverse_windows (x : Row) (hx : ¬Periodic x) (L w : Nat) :
    ∃ y : Row, ¬Periodic y ∧ ∀ i, ∃ j ≥ L, ∀ k ≤ w, k ≤ i → y (i-k) = x (j+k) := by
  obtain ⟨a,m,n,la,hm,hn,diff,em,en⟩ := fork x hx L w
  let D := m*n
  have pos : 0 < D := Nat.mul_pos hm hn
  let size (i : Nat) := if x (i/D) then m else n
  have hp (i) : 0 < size i := by unfold size; split <;> assumption
  have dvd (i) : size i ∣ D := by
    unfold size D
    split
    · exact ⟨n,rfl⟩
    · exact ⟨m,Nat.mul_comm _ _⟩
  let r (i : Nat) := a + size i - 1 - i % size i
  have large (i) : a ≤ r i := by
    have l := Nat.mod_lt i (hp i)
    unfold r; omega
  have jump (i k : Nat) (hk : k < w) : x (r i+k) = x (r (i+1)+1+k) := by
    by_cases turn : (i+1)%D=0
    · have mod (j) : (i+1)%size j = 0 := by rw [← Nat.mod_mod_of_dvd _ (dvd j),turn,Nat.zero_mod]
      have last := roll (i:=i) (hp i)
      have endi : i%size i+1=size i := by have := mod i; omega
      have e1 : r i=a := by unfold r; omega
      have e2 : r (i+1)+1=a+size (i+1) := by
        have := hp (i+1)
        unfold r; rw [mod];omega
      rw [e1,e2]
      unfold size; split
      · exact (em k hk).symm
      · exact (en k hk).symm
    · have eq : size (i+1)=size i := by unfold size; rw [((roll pos).resolve_left (fun h => turn h.1)).2]
      unfold r
      rw [eq]
      have h := Nat.mod_lt i (hp i)
      rcases roll (i:=i) (hp i) with ⟨z,hl⟩|⟨z,_⟩
      · have l : a+size i-1-i%size i=a := by omega
        rw [l,show a+size i-1-(i+1)%size i+1=a+size i by omega]
        unfold size; split
        · exact (em k hk).symm
        · exact (en k hk).symm
      · have := Nat.mod_lt (i+1) (hp i)
        congr 1; omega
  refine ⟨fun i => x (r i),?_,?_⟩
  · rintro ⟨N,p,p0,per⟩
    have atmul (k : Nat) : r (k*D) = a + (if x k then m else n) - 1 := by
      have div : size (k*D) ∣ k*D := Nat.dvd_mul_left_of_dvd (dvd _) _
      unfold r
      rw [Nat.mod_eq_zero_of_dvd div,Nat.sub_zero]
      unfold size; rw [Nat.mul_div_cancel _ pos]
    apply hx
    refine ⟨N,p,p0,fun i hi => ?_⟩
    have h := multiple (x:=fun i => x (r i)) (p:=p) per (i*D) (Nat.le_trans hi (Nat.le_mul_of_pos_right _ pos)) D
    change x (r (i*D+D*p)) = x (r (i*D)) at h
    rw [Nat.mul_comm D p, ← Nat.add_mul,atmul,atmul] at h
    cases v : x (i+p) <;> cases u : x i <;> simp [u,v,diff, Ne.symm diff] at h ⊢
  · intro i
    refine ⟨r i, Nat.le_trans la (large _),?_⟩
    intro k hk hi
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [Nat.succ_sub_succ]
      exact (ih i (by omega) (by omega)).trans (by
        rw [jump i k (by omega), show r (i+1)+1+k=r (i+1)+(k+1) by omega])

private def evolR (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun i => evolR x t i ^^ (evolR x t (i-1) || evolR x t (i-2))

private theorem right_step (x : Row) (t : Nat) : Step (evolR x t) (evolR x (t+1)) := by
  intro i; simp [evolR]

private theorem right_free (x : Row) (hx : ¬Periodic x) : ∀ t, ¬Periodic (evolR x t) := by
  intro t
  induction t with
  | zero => exact hx
  | succ t ih => exact fun h => ih (backward (right_step _ _) h)

private theorem nonperiodic {d : Nat → Column} (hd : Recurrence d)
    (h0 : d 0 0 = true) (clocks : PrefixClocks d) (s : Nat) : ¬Periodic (fun i => d i s) := by
  let x (t : Nat) (j : Int) := if j < 0 then false else d j.toNat (s+t)
  have edge : PointsLeft (x 0) := by
    have black (t : Nat) : d 0 t = true := by
      induction t with
      | zero => exact h0
      | succ t ih => exact (hd.1 t).trans ih
    exact ⟨black s, fun i hi => by simp [x,hi]⟩
  have ev (t : Nat) (j : Int) : evolve (x 0) t j = x t j := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      simp only [evolve,ih]
      by_cases h : j < 0
      · simp [x,Rule30Jen.rule,h,show j-2<0 by omega,show j-1<0 by omega]
      obtain ⟨k,rfl⟩ : ∃ k : Nat, j = (k : Int) := ⟨j.toNat,by omega⟩
      cases k with
      | zero => simpa [x, Rule30Jen.rule, Nat.add_assoc] using (hd.1 (s+t)).symm
      | succ k =>
        cases k with
        | zero => simpa [x, Rule30Jen.rule, Nat.add_assoc] using (hd.2.1 (s+t)).symm
        | succ k =>
          rw [show ((k+2:Nat):Int)-2=(k:Int) by omega,
              show ((k+2:Nat):Int)-1=((k+1:Nat):Int) by omega]
          simp only [x,show ¬(k:Int)<0 by omega,show ¬((k+1:Nat):Int)<0 by omega,
            show ¬((k+2:Nat):Int)<0 by omega,Int.toNat_natCast]
          exact (hd.2.2 k (s+t)).symm
  have ret (E : Nat) : ∃ p, 0 < p ∧ ∀ j ≤ (E:Int), evolve (x 0) p j = x 0 j := by
    obtain ⟨p,hp,H⟩ := clocks E
    refine ⟨p,hp,fun j hj => ?_⟩
    rw [ev]
    unfold x; split
    · rfl
    · exact H j.toNat (by omega) s (by omega)
  rintro ⟨b,q,hq,H⟩
  apply recurrent_edge_no_periodic_tail edge ret b q hq
  intro j hj
  have h := H j.toNat (by omega)
  simp [x,show ¬j<0 by omega, show ¬j+q<0 by omega,
    show (j+q).toNat=j.toNat+q by omega]
  exact h

/-- Each rectangle in the stream occurs in the given strip, moving two
positions deeper there per tick, with its
horizontal order reversed. This holds for all sufficiently deep windows
of any prescribed finite size and all dates in the prescribed horizon. -/
theorem transfer {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true)
    (clocks : PrefixClocks d) (s L W H : Nat) :
    ∃ z : Stream, ∀ i ≥ W+2*H, ∃ j ≥ L, ∀ t ≤ H, ∀ k ≤ W,
      z.row t (i-k) = d (j+k+2*t) (s+t) := by
  obtain ⟨y,hy,locality⟩ := reverse_windows _ (nonperiodic hd h0 clocks s) L (W+2*H)
  refine ⟨⟨evolR y,right_step y,right_free y hy⟩,fun i hi => ?_⟩
  obtain ⟨j,hj,start⟩ := locality i
  have run (t k : Nat) (h : k+2*t ≤ W+2*H) :
      evolR y t (i-k) = d (j+k+2*t) (s+t) := by
    induction t generalizing k with
    | zero => exact start k (by omega) (by omega)
    | succ t ih =>
      have h' := right_step y t (i-(k+2))
      rw [show i-(k+2)+2=i-k by omega, show i-(k+2)+1=i-(k+1) by omega] at h'
      rw [h',ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]
      rw [show j+(k+1)+2*t=j+k+2*t+1 by omega, show j+(k+2)+2*t=j+k+2*t+2 by omega,
        show j+k+2*(t+1)=j+k+2*t+2 by omega]
      exact (hd.2.2 (j+k+2*t) (s+t)).symm
  exact ⟨j,hj, fun t ht k hk => run t k (by omega)⟩

/-- A finite set of western dry dates is simultaneously dry on some
right-frame stream. The short reset words are palindromes. -/
theorem transfer_dry {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true)
    (clocks : PrefixClocks d) (s N : Nat) :
    ∃ z : Stream, ∀ t < N, Dry (fun i => d i (s+t)) → Dry (z.row t) := by
  classical
  let ok (t j : Nat) :=
    (¬(d j (s+t) = false ∧ d (j+1) (s+t) = true ∧ d (j+2) (s+t) = false)) ∧
    (¬(d j (s+t) = false ∧ d (j+1) (s+t) = true ∧ d (j+2) (s+t) = true ∧
       d (j+3) (s+t) = true ∧ d (j+4) (s+t) = true ∧ d (j+5) (s+t) = false))
  obtain ⟨L,hl⟩ := bound (P:=fun t a => Dry (fun i => d i (s+t)) → ∀ j ≥ a, ok t j)
    N (by
      intro t _
      by_cases e : Dry (fun i => d i (s+t))
      · obtain ⟨a,b⟩ := e
        exact ⟨a,fun _ => b⟩
      · exact ⟨0,fun v => False.elim (e v)⟩)
  obtain ⟨z,hz⟩ := transfer hd h0 clocks s L 5 N
  refine ⟨z,fun t ht h => ?_⟩
  obtain ⟨a,ha,good⟩ := hl t ht
  refine ⟨5+2*N,fun i hi => ?_⟩
  have tile (w : Nat) : ∃ j ≥ a, ∀ k ≤ 5, z.row t (i+w-k) = d (j+k) (s+t) := by
    obtain ⟨j,hj,u⟩ := hz (i+w) (by omega)
    refine ⟨j+2*t,by omega,fun k hk => ?_⟩
    rw [u t (by omega) k hk,show j+k+2*t=j+2*t+k by omega]
  constructor
  · obtain ⟨j,hj,u⟩ := tile 2
    have v := (good h j hj).1
    rintro ⟨A,B,C⟩
    apply v
    exact ⟨(u 0 (by decide)).symm.trans C,(u 1 (by decide)).symm.trans B,
      (u 2 (by decide)).symm.trans A⟩
  · obtain ⟨j,hj,u⟩ := tile 5
    rintro ⟨A,B,C,D,E,F⟩
    apply (good h j hj).2
    exact ⟨(u 0 (by decide)).symm.trans F,(u 1 (by decide)).symm.trans E,
      (u 2 (by decide)).symm.trans D,(u 3 (by decide)).symm.trans C,
      (u 4 (by decide)).symm.trans B,(u 5 (by decide)).symm.trans A⟩

/-- Any uniform finite-interval bound on right-frame misses carries over
to each pointed recurrent left strip. -/
theorem transfer_bound {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true)
    (clocks : PrefixClocks d) (s N q B : Nat)
    (right : ∀ z : Stream, q * misses z.row 0 N ≤ B) :
    q * misses (fun t i => d i t) s N ≤ B := by
  classical
  obtain ⟨z,hz⟩ := transfer_dry hd h0 clocks s N
  have le (n : Nat) (hn : n ≤ N) :
      misses (fun t i => d i t) s n ≤ misses z.row 0 n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      change misses (fun t i => d i t) s n + (if Dry (fun i => d i (s+n)) then 1 else 0) ≤
        misses z.row 0 n + (if Dry (z.row (0+n)) then 1 else 0)
      apply Nat.add_le_add (ih (by omega))
      rw [Nat.zero_add]
      split
      · rename_i h
        simp [hz n hn h]
      · exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left q (le N (Nat.le_refl _))) (right z)

/-- No exceptional phases on this side. In every n ticks, at least
(5n-16)/7 see arbitrarily deep 010 or 011110 in the recurrent strip. -/
theorem west_count {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true)
    (clocks : PrefixClocks d) (s n : Nat) :
    7 * misses (fun t i => d i t) s n ≤ 2*n + 16 :=
  transfer_bound hd h0 clocks s n _ _ (fun z => count_bound z 0 n)


open Rule30UniversalLeftSide Rule30EveryKStatement
open Rule30RecurrentStrip (Clock)

-- These two private helpers are from the kit's Rule30ResetCompactness.
-- In a kit patch expose and reuse them there instead.
private def orbit (x : Nat → Bool) : Nat → Nat → Bool
  | 0 => x
  | t+1 => fun | 0 => orbit x t 0
               | 1 => orbit x t 0 || orbit x t 1
               | j+2 => xor (orbit x t j) (orbit x t (j+1) || orbit x t (j+2))

private theorem orbit_prefix {x v w n} (hn : n ≤ w)
    (bits : ∀ j, j < n → v.testBit j = x j) (t : Nat) :
    ∀ j, j < n → (bandAt w v t).testBit j = orbit x t j := by
  induction t with
  | zero => exact bits
  | succ t ih =>
    intro j hj
    cases j with
    | zero => exact (stepK_bit_zero (by omega) _).trans (ih 0 hj)
    | succ j =>
      cases j with
      | zero => rw [bandAt, rowAt, stepK_bit_one (by omega), ih 0 (by omega), ih 1 hj]; rfl
      | succ j => rw [bandAt, rowAt, stepK_bit_step (by omega), ih j (by omega), ih (j+1) (by omega), ih (j+2) hj]; rfl


/-- The complete factor, including the unconstrained bit at j, fits in
the band. This definition uses only the two shortest reset lengths. -/
def Found (lo b v : Nat) : Prop :=
  ∃ j m, lo ≤ j ∧ m ≤ 1 ∧ j+3*m+4 ≤ b ∧ resetAt v j m = true

private theorem detect (x : Row) (h : ¬Dry x) (lo : Nat) :
    ∃ B, ∀ v b : Nat, B ≤ b → (∀ i < B, v.testBit i = x i) → Found lo b v := by
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨lo+1,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have nohit (m : Nat) (hm : m ≤ 1) (a : x (j+1) = false)
      (b : ∀ k < 3*m+1, x (j+2+k) = true) (c : x (j+3*m+3) = false) : False := by
    apply no
    refine ⟨j+3*m+4,fun v B le bits => ⟨j,m,by omega,hm,le,?_⟩⟩
    simp only [resetAt, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
    exact ⟨⟨(bits _ (by omega)).trans a,(bits _ (by omega)).trans c⟩,
      fun k hk => (bits _ (by omega)).trans (b k hk)⟩
  constructor
  · rintro ⟨a,b,c⟩
    refine nohit 0 (by decide) a ?_ c
    intro k hk; have : k=0 := by omega
    subst k; exact b
  · rintro ⟨a,b,c,d,e,f⟩
    refine nohit 1 (by decide) a ?_ f
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact b
    · exact c
    · exact d
    · exact e

/-- All dates wet in a single stream have complete resets in each
of k consecutive disjoint spatial intervals. -/
def Levels (N lo w v : Nat) (z : Stream) : Nat → Nat → Prop
  | 0, B => lo = B
  | k+1, B => ∃ mid ≤ B, Levels N lo w v z k mid ∧
      ∀ t < N, ¬Dry (z.row t) → Found mid B (bandAt w v t)

/-- For every finite horizon and omission there is a single band end
that works on every periodic odd band, independently of its period.
One witness stream serves all requested layers simultaneously. -/
theorem common_levels (N lo k : Nat) :
    ∃ B, ∀ w v p, B ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ z : Stream, ∃ b ≤ B, Levels N lo w v z k b := by
  classical
  apply Classical.byContradiction
  intro fail
  simp only [not_exists, Classical.not_forall] at fail
  let w := fun i => (fail i).choose
  let vs := fun i => (fail i).choose_spec
  let v := fun i => (vs i).choose
  let ps := fun i => (vs i).choose_spec
  let p := fun i => (ps i).choose
  let data := fun i => (ps i).choose_spec
  have wide (i) : i ≤ w i := (data i).1
  have odd (i) : OddBand (w i) (v i) := (data i).2.1
  have pos (i) : 0 < p i := (data i).2.2.1
  have cyc (i) : bandAt (w i) (v i) (p i) = v i := (data i).2.2.2.1
  have bad := fun i => (data i).2.2.2.2
  obtain ⟨x, approx⟩ := Rule30BinaryLimits.limit_prefix (fun i j => (v i).testBit j)
  let d := fun j t => orbit x t j
  have recurrence : Recurrence d := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have edge : d 0 0 = true := by
    obtain ⟨i, _, hx⟩ := approx 1 1
    exact (hx 0 (by decide)).symm.trans (odd i).2
  have clocks (m) : ∃ q, 0 < q ∧ Clock d m q := by
    obtain ⟨i,hi,hx⟩ := approx (m+1) (m+1)
    have agree := orbit_prefix (Nat.le_trans hi (wide i)) hx
    refine ⟨p i, pos i, fun j hj t _ => ?_⟩
    change orbit x (t+p i) j = orbit x t j
    rw [← agree _ j (by omega), ← agree _ j (by omega), bandAt, rowAt_add_period (cyc i)]

  obtain ⟨z,hz⟩ := transfer_dry recurrence edge clocks 0 N
  have build (r : Nat) : ∃ B, ∀ i ≥ B, (∀ j < B, (v i).testBit j = x j) →
      Levels N lo (w i) (v i) z r B := by
    induction r with
    | zero => exact ⟨lo,fun _ _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨mid,below⟩ := ih
      obtain ⟨B,hB⟩ := bound (P:=fun t b => ¬Dry (z.row t) →
          ∀ v c : Nat, b ≤ c → (∀ j < b, v.testBit j = d j t) → Found mid c v) N (by
        intro t ht
        by_cases H : Dry (z.row t)
        · exact ⟨0,fun hn => False.elim (hn H)⟩
        have neg : ¬Dry (fun j => d j t) := by
          intro u; exact H (hz t ht (by simpa using u))
        obtain ⟨b,hb⟩ := detect _ neg mid
        exact ⟨b,fun _ => hb⟩)
      refine ⟨B+mid,fun i hi hx => ⟨mid,by omega,below i (by omega)
        (fun j hj => hx j (by omega)),fun t ht hn => ?_⟩⟩
      obtain ⟨b,hb,H⟩ := hB t ht
      exact H hn _ _ (by omega) (fun j hj =>
        orbit_prefix (Nat.le_trans hi (wide i)) hx t j (by omega))
  obtain ⟨B,hB⟩ := build k
  obtain ⟨i,hi,hx⟩ := approx B B
  exact bad i z B ⟨hi,hB i hi hx⟩

theorem uniform_transfer (N lo : Nat) :
    ∃ B, ∀ w v p, B ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ z : Stream, ∀ t < N, ¬Found lo B (bandAt w v t) → Dry (z.row t) := by
  obtain ⟨B,H⟩ := common_levels N lo 1
  refine ⟨B,fun w v p hw hv hp hc => ?_⟩
  obtain ⟨z,b,hb,mid,_,e,ok⟩ := H w v p hw hv hp hc
  change lo=mid at e
  subst mid
  refine ⟨z,fun t ht no => Classical.byContradiction (fun hn => no ?_)⟩
  obtain ⟨j,m,hj,hm,fit,r⟩ := ok t ht hn
  exact ⟨j,m,hj,hm,by omega,r⟩

noncomputable def missing (w v lo B : Nat) : Nat → Nat := by
  classical
  exact fun n => Nat.rec 0 (fun t r => r + if Found lo B (bandAt w v t) then 0 else 1) n

/-- A finite test of the western band, uniform over widths, edge phases
and clock lengths. Its coefficient is inherited from any right-frame bound. -/
theorem uniform_count_of (N lo q A : Nat) (right : ∀ z : Stream, q * misses z.row 0 N ≤ A) :
    ∃ B, ∀ w v p, B ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      q * missing w v lo B N ≤ A := by
  classical
  obtain ⟨B,H⟩ := uniform_transfer N lo
  refine ⟨B, fun w v p hw hv hp hc => ?_⟩
  obtain ⟨z,hz⟩ := H w v p hw hv hp hc
  have le (n : Nat) (hn : n ≤ N) : missing w v lo B n ≤ misses z.row 0 n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      change missing w v lo B n + (if Found lo B (bandAt w v n) then 0 else 1) ≤
        misses z.row 0 n + (if Dry (z.row (0+n)) then 1 else 0)
      apply Nat.add_le_add (ih (by omega))
      rw [Nat.zero_add]
      split
      · exact Nat.zero_le _
      · rename_i no; simp [hz n hn no]
  exact Nat.le_trans (Nat.mul_le_mul_left q (le N (Nat.le_refl _))) (right z)

theorem uniform_count (N lo : Nat) :
    ∃ B, ∀ w v p, B ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      7 * missing w v lo B N ≤ 2*N+16 :=
  uniform_count_of N lo _ _ (fun z => count_bound z 0 N)

-- Four further private helpers from Rule30ResetCompactness.
private theorem descending_find (test : Nat → Bool) {j : Nat} (ok : test j = true)
    (n : Nat) (inside : j < n) :
    ∃ cut, (List.range n).reverse.find? test = some cut ∧ j ≤ cut := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons]
    split <;> rename_i h
    · exact ⟨n, rfl, by omega⟩
    · exact ih (by apply Nat.lt_of_le_of_ne (by omega); intro eq; subst j; simp [h] at ok)

private theorem find_cut {v j m a : Nat} (fits : j+3*m+4 ≤ a) (reset : resetAt v j m = true) :
    ∃ cut, firstReset v a = some cut ∧ j ≤ cut := by
  apply descending_find _ _ a (by omega)
  apply List.any_eq_true.mpr
  exact ⟨m, List.mem_range.mpr (by omega), by simp [fits, reset]⟩

private theorem advance (w v t q : Nat) :
    bandAt w (bandAt w v t) q = bandAt w v (q+t) := by
  induction q with
  | zero => simp [bandAt, rowAt]
  | succ q ih => rw [Nat.succ_add]; exact congrArg (bandStep w) ih

private theorem phase_odd {w v} (odd : OddBand w v) (hw : 0 < w) (t : Nat) :
    OddBand w (bandAt w v t) := by
  induction t with
  | zero => exact odd
  | succ t ih => exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), (stepK_bit_zero hw _).trans ih.2⟩

private theorem earlier {w v p : Nat} (hp : 0 < p) (cyc : bandAt w v p = v) (s d : Nat) :
    bandAt w (bandAt w v (s+d)) ((p-d%p)%p) = bandAt w v s := by
  rw [advance]
  have hh : d%p + d/p*p = d := by rw [Nat.mul_comm,Nat.mod_add_div]
  have hl := Nat.mod_lt d hp
  by_cases zero : d%p=0
  · rw [zero,Nat.sub_zero,Nat.mod_self,Nat.zero_add,← hh]
    rw [zero,Nat.zero_add]
    exact rowAt_add_mul cyc s (d/p)
  · have e : (p-d%p)%p + (s+d) = s + (d/p+1)*p := by
      rw [Nat.mod_eq_of_lt (show p-d%p<p by omega),Nat.succ_mul]
      omega
    rw [e]
    exact rowAt_add_mul cyc s (d/p+1)

private theorem scan_levels {N w v p b k t d : Nat} {z : Stream}
    (hp : 0 < p) (cyc : bandAt w v p = v) (L : Levels N 0 w v z k b)
    (ht : t+k ≤ N) (wet : ∀ i < k, ¬Dry (z.row (t+i)))
    (f a : Nat) (hf : k ≤ f) (ha : b ≤ a) (hw : a ≤ w) :
    k ≤ schedule w (bandAt w v (t+k-1+d)) p f d a := by
  induction k generalizing b d f a with
  | zero => omega
  | succ k ih =>
    obtain ⟨mid,_,low,get⟩ := L
    obtain ⟨j,m,mj,_,fit,reset⟩ := get (t+k) (by omega) (wet k (by omega))
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨cut,chosen,hcut⟩ := find_cut (a:=a) (by omega) reset
      obtain ⟨n,inside,_⟩ := Rule30EveryKCascade.firstReset_spec chosen
      rw [show t+(k+1)-1+d=t+k+d by omega,schedule,earlier hp cyc,chosen]
      change k+1 ≤ 1 + schedule w (bandAt w v (t+k+d)) p f (d+1) cut
      by_cases z0 : k=0
      · omega
      have sub := ih (d:=d+1) low (by omega) (fun i hi => wet i (by omega)) f cut
        (by omega) (by omega) (by omega)
      rw [show t+k-1+(d+1)=t+k+d by omega] at sub
      omega

/-- Every length-k stretch of wet dates in a single right-frame witness
yields k greedy inverse steps at its last date, after shifting the origin
back k-1. The width is common across cycles and independent of p. -/
theorem run_transfer (N k : Nat) (hk : 0 < k) :
    ∃ u ≥ k, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ z : Stream, ∀ t < N, (∀ i < k, ¬Dry (z.row (t+i))) →
        k ≤ phaseCapacity w (bandAt w v t) p := by
  obtain ⟨B,H⟩ := common_levels (N+k-1) 0 k
  refine ⟨B+k,by omega,fun w v p hw odd hp cyc => ?_⟩
  let q := (p-(k-1)%p)%p
  have rot : bandAt w (bandAt w v q) p = bandAt w v q := by
    rw [advance,Nat.add_comm p q]; exact rowAt_add_period cyc q
  obtain ⟨z,b,hb,L⟩ := H w _ p (by omega) (phase_odd odd (by omega) q) hp rot
  refine ⟨z,fun t ht wet => ?_⟩
  have sub := scan_levels (t:=t) (d:=0) hp rot L (by omega) wet w w
    (by omega) (by omega) (Nat.le_refl _)
  rw [Nat.add_zero,show t+k-1=t+(k-1) by omega,advance,Nat.add_comm _ q,← advance] at sub
  unfold q at sub
  rwa [earlier hp cyc] at sub

theorem run_capacity_of {N k : Nat} (hk : 0 < k)
    (right : ∀ z : Stream, ∃ t < N, ∀ i < k, ¬Dry (z.row (t+i))) :
    ∃ u ≥ k, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      ∃ t < N, k ≤ phaseCapacity w (bandAt w v t) p := by
  obtain ⟨u,hu,H⟩ := run_transfer N k hk
  refine ⟨u,hu,fun w v p hw odd hp cyc => ?_⟩
  obtain ⟨z,ok⟩ := H w v p hw odd hp cyc
  obtain ⟨t,ht,h⟩ := right z
  exact ⟨t,ht,ok t ht h⟩

/-- At date t, the greedy scanner can complete k layers for any
sufficiently deep entrance, at the prescribed layer offset d. -/
def Ready (w v p k d u t : Nat) : Prop :=
  ∀ fuel a, k ≤ fuel → u ≤ a → a ≤ w → k ≤ schedule w (bandAt w v t) p fuel d a

noncomputable def failures (P : Nat → Prop) : Nat → Nat := by
  classical
  exact fun n => Nat.rec 0 (fun t r => r + if P t then 0 else 1) n

private theorem combine {P Q : Nat → Prop} {w v lo B : Nat}
    (yes : ∀ t, P t → Found lo B (bandAt w v t) → Q t) (n : Nat) :
    failures Q n ≤ failures P n + missing w v lo B n := by
  classical
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change failures Q n + (if Q n then 0 else 1) ≤
      failures P n + (if P n then 0 else 1) +
      (missing w v lo B n + (if Found lo B (bandAt w v n) then 0 else 1))
    have := yes n
    split <;> split <;> split <;> first | omega | solve_by_elim | (exfalso; exact ‹¬Q n› (this (by assumption) (by assumption)))

/-- Transfer a right-tail estimate across k successive inverse layers
of the actual greedy scanner, uniformly over all sufficiently wide
periodic odd bands. Neither independence nor a lower bound on p is needed. -/
theorem schedule_bound_of (N q A : Nat) (right : ∀ z : Stream, q * misses z.row 0 N ≤ A)
    (k : Nat) : ∃ u ≥ k, ∀ w v p d, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      q * failures (Ready w v p k d u) N ≤ k*A := by
  induction k with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun w v p d _ _ _ _ => ?_⟩
    have all (t : Nat) : Ready w v p 0 d 0 t := fun _ _ _ _ _ => Nat.zero_le _
    have z (n : Nat) : failures (Ready w v p 0 d 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        classical
        change failures (Ready w v p 0 d 0) n + (if Ready w v p 0 d 0 n then 0 else 1) = 0
        simp [ih,all]
    simp [z]
  | succ k ih =>
    obtain ⟨u,hu,sub⟩ := ih
    obtain ⟨B,window⟩ := uniform_count_of N u q A right
    refine ⟨B+u+1,by omega,fun w v p d hw odd hp cyc => ?_⟩
    let z := (p-d%p)%p
    have rot : bandAt w (bandAt w v z) p = bandAt w v z := by
      rw [advance,Nat.add_comm p z];exact rowAt_add_period cyc z
    have cap := window w _ p (by omega) (phase_odd odd (by omega) z) hp rot
    have low := sub w v p (d+1) (by omega) odd hp cyc
    have chain (t : Nat) (prior : Ready w v p k (d+1) u t)
        (found : Found u B (bandAt w (bandAt w v z) t)) :
        Ready w v p (k+1) d (B+u+1) t := by
      intro fuel a f l r
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [advance,Nat.add_comm t z,← advance] at found
        obtain ⟨j,m,uj,_,fit,reset⟩ := found
        obtain ⟨cut,chosen,hcut⟩ := find_cut (a:=a) (by omega) reset
        obtain ⟨n,inside,_⟩ := Rule30EveryKCascade.firstReset_spec chosen
        have ok := prior fuel cut (by omega) (by omega) (by omega)
        unfold z at chosen
        rw [schedule,chosen]
        change k+1 ≤ 1 + schedule w (bandAt w v t) p fuel (d+1) cut
        omega
    have total := Nat.mul_le_mul_left q (combine chain N)
    rw [Nat.mul_add] at total
    rw [Nat.succ_mul]
    omega

private theorem failures_mono {P Q : Nat → Prop} (yes : ∀ t, P t → Q t) (n : Nat) :
    failures Q n ≤ failures P n := by
  classical
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change failures Q n + (if Q n then 0 else 1) ≤ failures P n + (if P n then 0 else 1)
    apply Nat.add_le_add ih
    by_cases h : P n
    · simp [yes n h,h]
    · simp only [h]; split <;> decide

theorem capacity_bound_of (N q A : Nat) (right : ∀ z : Stream, q * misses z.row 0 N ≤ A)
    (k : Nat) : ∃ u ≥ k, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      q * failures (fun t => k ≤ phaseCapacity w (bandAt w v t) p) N ≤ k*A := by
  classical
  obtain ⟨u,hu,H⟩ := schedule_bound_of N q A right k
  refine ⟨u,hu,fun w v p hw odd hp cyc => ?_⟩
  let C := fun t => k ≤ phaseCapacity w (bandAt w v t) p
  let R := Ready w v p k 0 u
  have le (n : Nat) : failures C n ≤ failures R n :=
    failures_mono (fun t (h : R t) => h w w (by omega) hw (Nat.le_refl _)) n
  exact Nat.le_trans (Nat.mul_le_mul_left q (le N)) (H w v p 0 hw odd hp cyc)

/-- Unconditional quantitative coverage of inverse scans. A common width
works across all phases and all cycle periods, for each chosen window. -/
theorem capacity_bound (N k : Nat) :
    ∃ u ≥ k, ∀ w v p, u ≤ w → OddBand w v → 0 < p → bandAt w v p = v →
      7 * failures (fun t => k ≤ phaseCapacity w (bandAt w v t) p) N ≤ k*(2*N+16) :=
  capacity_bound_of N 7 _ (fun z => count_bound z 0 N) k

end Ruliology.CellularAutomata.Rule30WestTransfer

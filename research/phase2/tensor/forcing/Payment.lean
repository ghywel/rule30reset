module
public import Splits

/-!
# The number of cancellations needed to hide the moving edge

Each starting date marks a partial binary string. At offset i mark the
actual west bit if a hidden split exists against any other recorded date,
with a matching i-tick joint past. Under a clock the strings of starts on
each phase disagree somewhere both have a mark. Count their extensions.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Payment
open Rule30Jen

def Hidden (H v i : Nat) : Prop :=
  v < H ∧ ∃ w < H, Past true i v w ∧ W v ≠ W w ∧ Y v ≠ Y w

def Safe (H s : Nat) := ∀ i, ¬Hidden H (s+i) i

theorem reverse {H v w i : Nat} (a : v < H) (b : w < H)
    (h : Past true i v w) (d : W v ≠ W w) (e : Y v ≠ Y w) :
    Hidden H v i ∧ Hidden H w i := by
  have k : Past true i w v :=
    ⟨h.2.1,h.1,fun j l => (h.2.2.1 j l).symm,fun x j l m => (h.2.2.2 x j l m).symm⟩
  exact ⟨⟨a,w,b,h,d,e⟩,b,v,a,k,Ne.symm d,Ne.symm e⟩

theorem conflict {T p H t u : Nat} (per : ∀ v ≥ T, C (v+p) = C v)
    (a : T ≤ t) (b : t < u) (c : 2*u ≤ H) (ph : t%p=u%p) :
    ∃ i < u, Hidden H (t+i) i ∧ Hidden H (u+i) i ∧ W (t+i) ≠ W (u+i) := by
  obtain ⟨i,k,g,_,d,e,_⟩ := periodicCancel per a b ph
  obtain ⟨x,y⟩ := reverse (by omega : t+i < H) (by omega : u+i < H) g d e
  exact ⟨i,k,x,y,d⟩

/-- A single uncharged start excludes every clock that could compare
it to either the preceding or the following occurrence of that phase. -/
theorem isolate {T p H s : Nat} (hp : 0 < p) (per : ∀ v ≥ T, C (v+p) = C v)
    (a : T ≤ s) (b : 2*s ≤ H) (z : Safe H s) : s < T+p ∧ H < 2*(s+p) := by
  constructor
  · apply Classical.byContradiction
    intro no
    have ph : (s-p)%p=s%p := by
      have e := Nat.add_mod_right (s-p) p
      rw [Nat.sub_add_cancel (by omega)] at e
      exact e.symm
    obtain ⟨i,_,_,g,_⟩ := conflict per (by omega : T ≤ s-p) (by omega) b ph
    exact z i g
  · apply Classical.byContradiction
    intro no
    obtain ⟨i,_,g,_⟩ := conflict per a (by omega : s < s+p) (by omega : 2*(s+p) ≤ H)
      (Nat.add_mod_right _ _).symm
    exact z i g

/-- Any such starts with unbounded age would suffice. -/
theorem safeDates (h : ∀ n, ∃ s ≥ n, Safe (2*s) s) : ¬EventuallyPeriodic C := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨s,a,g⟩ := h (T+p)
  have := (isolate hp per (by omega) (by omega) g).1
  omega

open Classical in
noncomputable def bit (x : Prop) : Nat := if x then 1 else 0
private theorem yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
private theorem no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem add (f g : Nat → Nat) (n) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem mono {f g : Nat → Nat} {n : Nat} (h : ∀ s < n, f s ≤ g s) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i a => h i (by omega))) (h n (by omega))

private theorem zero {f : Nat → Nat} {n : Nat} (h : ∀ s < n, f s = 0) : total f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,h _ (by omega),ih (fun s k => h _ (by omega)),Nat.add_zero]

private theorem ones {P : Nat → Prop} {n : Nat}
    (h : ∀ s < n, ∀ t < n, s < t → P s → P t → False) :
    total (fun i => bit (P i)) n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total]
    by_cases e : P n
    · rw [yes e,zero (f:=fun i => bit (P i)) (n:=n)
        (fun s k => no fun a => h s (by omega) n (by omega) k a e)]; omega
    · rw [no e,Nat.add_zero]
      exact ih fun s a t b => h s (by omega) t (by omega)

private theorem packed {P : Nat → Prop} {n k : Nat} (label : Nat → Nat)
    (bound : ∀ s < n, P s → label s < k)
    (sep : ∀ s < n, ∀ t < n, s < t → P s → P t → label s ≠ label t) :
    total (fun i => bit (P i)) n ≤ k := by
  induction k generalizing P with
  | zero =>
    rw [zero (f:=fun i => bit (P i)) (n:=n)
      (fun s a => no fun h => Nat.not_lt_zero _ (bound s a h))]; omega
  | succ k ih =>
    let L := fun i => P i ∧ label i < k
    let R := fun i => P i ∧ label i = k
    have low := ih (P:=L) (fun _ _ a => a.2) (fun s a t b x u v => sep s a t b x u.1 v.1)
    have high := ones (n:=n) (P:=R) fun s a t b x u v =>
      sep s a t b x u.1 v.1 (u.2.trans v.2.symm)
    refine Nat.le_trans (mono (g:=fun i => bit (L i)+bit (R i)) ?_) ?_
    · intro i m
      by_cases e : P i
      · rw [yes e]
        rcases Nat.lt_or_ge (label i) k with h|h
        · rw [yes (show L i from ⟨e,h⟩)];omega
        · have := bound i m e
          rw [yes (show R i from ⟨e,by omega⟩)];omega
      rw [no e];omega
    rw [add]
    omega

/-- One candidate string tests all starts against their own marks. -/
def Fits (H s n : Nat) (x : Nat → Bool) : Prop :=
  ∀ i < n, Hidden H (s+i) i → W (s+i) = x i

noncomputable def marks (H s : Nat) (n : Nat) :=
  total (fun i => bit (Hidden H (s+i) i)) n

private theorem atMost (H s n : Nat) : marks H s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change marks H s n + bit (Hidden H (s+n) n) ≤ n+1
    unfold bit
    split <;> omega

private theorem halve (H s n : Nat) (P : Nat → Prop) :
    bit (P s) * 2^(n+1-marks H s (n+1)) =
      bit (P s ∧ (Hidden H (s+n) n → W (s+n) = false)) * 2^(n-marks H s n)
      + bit (P s ∧ (Hidden H (s+n) n → W (s+n) = true)) * 2^(n-marks H s n) := by
  have a := atMost H s n
  have b : marks H s (n+1) = marks H s n + bit (Hidden H (s+n) n) := rfl
  rw [b]
  by_cases e : Hidden H (s+n) n
  · cases W (s+n) <;> by_cases u : P s <;> simp [bit,e,u] <;> split <;> simp_all
  · rw [no e,show n+1-(marks H s n+0)=n-marks H s n+1 by omega,Nat.pow_succ]
    simp [e,Nat.mul_two, Nat.mul_add]

/-- Double count all completions of the partial strings, in integers. -/
theorem count {H B L K : Nat} (P : Nat → Prop)
    (h : ∀ x, total (fun s => bit (P s ∧ Fits H s L x)) B ≤ K) :
    total (fun s => bit (P s)*2^(L-marks H s L)) B ≤ K*2^L := by
  induction L generalizing P with
  | zero =>
    have a := h (fun _ => false)
    have z (s : Nat) : marks H s 0 = 0 := rfl
    simpa [Fits,z] using a
  | succ n ih =>
    let Q (b : Bool) (s : Nat) := P s ∧ (Hidden H (s+n) n → W (s+n) = b)
    have bound (b : Bool) : total (fun s => bit (Q b s) * 2^(n-marks H s n)) B ≤ K*2^n := by
      apply ih
      intro x
      refine Nat.le_trans (mono ?_) (h (fun i => if i=n then b else x i))
      intro s _
      by_cases g : Q b s ∧ Fits H s n x
      · have y : Fits H s (n+1) (fun i => if i=n then b else x i) := by
          intro i l a
          by_cases k : i=n
          · subst i; simp [g.1.2 a]
          simp only [ite_eq_right k]
          exact g.2 i (by omega) a
        rw [yes g,yes (And.intro g.1.1 y)];omega
      · rw [no g]; exact Nat.zero_le _
    have g := Nat.add_le_add (bound false) (bound true)
    rw [← add] at g
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    refine Nat.le_trans (mono ?_) g
    intro s _
    exact Nat.le_of_eq (halve H s n P)

/-- A cut at any T. Starts T,…,B−1 cannot survive the same template
on the same clock phase. -/
theorem kraft {T p B H : Nat} (hp : 0 < p) (per : ∀ v ≥ T, C (v+p) = C v)
    (big : 2*B ≤ H) :
    total (fun s => bit (T ≤ s)*2^(B-marks H s B)) B ≤ p*2^B := by
  apply count
  intro x
  apply packed (fun s => s%p) (fun s _ _ => Nat.mod_lt s hp)
  rintro t _ u l e ⟨a,y⟩ ⟨_,z⟩ ph
  obtain ⟨i,k,h,g,ne⟩ := conflict per a e (by omega : 2*u ≤ H) ph
  exact ne ((y i (by omega) h).trans (z i (by omega) g).symm)

/-- Start age plus period has a lower bound independent of the cut. -/
theorem combined {T p B H : Nat} (hp : 0 < p) (per : ∀ v ≥ T, C (v+p) = C v)
    (big : 2*B ≤ H) :
    total (fun s => 2^(B-marks H s B)) B ≤ (T+p)*2^B := by
  have bound := kraft hp per big
  rw [Nat.add_mul]
  let g := fun s => bit (T ≤ s)*2^(B-marks H s B)
  let f := fun s => 2^(B-marks H s B)
  have cap (n : Nat) : total f n ≤ T*2^B + total g n := by
    suffices total f n ≤ min n T*2^B + total g n from
      Nat.le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) _)
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total,total]
      by_cases a : T ≤ n
      · have e : g n = f n := by simp [g,f,yes a]
        rw [e, Nat.min_eq_right (by omega : T ≤ n+1)]
        rw [Nat.min_eq_right a] at ih
        omega
      · have e : f n ≤ 2^B := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        rw [Nat.min_eq_left (by omega : n+1 ≤ T), Nat.succ_mul]
        rw [Nat.min_eq_left (by omega : n ≤ T)] at ih
        omega
  exact Nat.le_trans (cap B) (Nat.add_le_add_left bound _)

theorem growth (h : ∀ k : Nat, ∃ B H : Nat, 2*B ≤ H ∧
    k*2^B < total (fun s => 2^(B-marks H s B)) B) : ¬EventuallyPeriodic C := by
  rintro ⟨T,p,hp,per⟩
  obtain ⟨B,H,b,g⟩ := h (T+p)
  exact Nat.not_lt_of_le (combined hp per b) g

/-- Read the centre first at each decision. The west bit used to
produce that centre need not match once the centre has differed. -/
def Heard (t u : Nat) : Prop :=
  ∃ i, C (t+i) ≠ C (u+i) ∧ (∀ j < i, C (t+j) = C (u+j)) ∧
    ∀ j, j+1 < i → W (t+j) = W (u+j)

theorem firstFree {T p u : Nat} (hp : 0 < p) (per : ∀ v ≥ T, C (v+p) = C v)
    (free : ∀ t < u, Heard t u) : u < T+p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,ne,_⟩ := free (u-p) (by omega)
  apply ne
  rw [← per (u-p+i) (by omega),show u-p+i+p=u+i by omega]

private def code (s p : Nat) : Nat → Nat
  | 0 => s%p
  | n+1 => 2*code s p n + (C (s+n)).toNat

private theorem cap (s p n : Nat) (hp : 0 < p) : code s p n < p*2^n := by
  induction n with
  | zero => simpa [code] using Nat.mod_lt s hp
  | succ n ih =>
    rw [code,Nat.pow_succ,← Nat.mul_assoc]
    cases C (s+n) <;> simp [Bool.toNat] <;> omega

private theorem decode {s t p n : Nat} (e : code s p n = code t p n) :
    s%p = t%p ∧ ∀ i < n, C (s+i) = C (t+i) := by
  induction n with
  | zero => exact ⟨e,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    have f : code s p n = code t p n ∧ C (s+n) = C (t+n) := by
      rw [code,code] at e
      cases a : C (s+n) <;> cases b : C (t+n) <;>
        simp [a,b,Bool.toNat] at * <;> omega
    obtain ⟨x,k⟩ := ih f.1
    refine ⟨x,?_⟩
    intro i h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl|z
    · exact f.2
    · exact k i z

def Family (B : Nat) (P : Nat → Prop) : Prop :=
  ∀ t < B, ∀ u < B, t < u → P t → P u → Heard t u

/-- More than N + p·2^(n+1) pairwise heard starts force an audible
n-step joint history, on a common phase and beyond the chosen cutoff. -/
theorem locate {n p N B : Nat} {P : Nat → Prop} (hp : 0 < p) (f : Family B P)
    (large : N+p*2^(n+1) < total (fun s => bit (P s)) B) :
    ∃ v w, N+n ≤ v ∧ v < w ∧ v%p=w%p ∧ Past true n v w ∧ C (v+1) ≠ C (w+1) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt large
  let label := fun s => if s < N then s else N+code s p (n+1)
  apply packed label
  · intro s _ _
    have := cap s p (n+1) hp
    unfold label
    split <;> omega
  intro t a u b l m k e
  have x : N ≤ t ∧ code t p (n+1) = code u p (n+1) := by
    unfold label at e
    split at e <;> split at e <;> omega
  obtain ⟨d,z⟩ := decode x.2
  obtain ⟨i,ne,cc,ww⟩ := f t a u b l m k
  have hi : n+1 ≤ i := Nat.le_of_not_gt fun j => ne (z _ j)
  cases i with
  | zero => omega
  | succ i =>
    rw [← Nat.add_assoc,← Nat.add_assoc] at ne
    refine no ⟨t+i,u+i,by omega,by omega,phase d i,⟨by omega,by omega,?_,?_⟩,ne⟩
    · intro j h
      rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
      exact cc _ (by omega)
    · intro _ j h g
      rw [show t+i-j=t+(i-j) by omega,show u+i-j=u+(i-j) by omega]
      exact ww _ (by omega)

theorem width (wide : ∀ k : Nat, ∃ B P, Family B P ∧ k < total (fun s => bit (P s)) B) :
    ∃ r s, out r ≠ out s ∧ Survives true r s := by
  apply fixedFaces
  intro n p N hp
  obtain ⟨B,P,f,h⟩ := wide (N+p*2^(n+1))
  exact locate hp f h

end Ruliology.CellularAutomata.Rule30Branches.Payment

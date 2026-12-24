module
public import Ruliology.CellularAutomata.Rule30WesternCut

@[expose] public section
namespace Ruliology.CellularAutomata.S59Review
open Rule30WesternCut Rule30LeftAntiPeriod Rule30AntitheticGreenAndTauberian
open Rule30FiniteDiagonals

/-- A permanently white input followed by a complemented-at-lag input latches
the next bit black. The fourth bit reads the second with delay one and negation. -/
theorem post_white_complement {a b c d : Nat → Bool} {S p : Nat}
    (updateBlack : ∀ t, c (t+1) = xor (a t) (b t || c t))
    (updateComplement : ∀ t, d (t+1) = xor (b t) (c t || d t))
    (white : ∀ t, S ≤ t → a t = false)
    (opposite : ∀ t, S ≤ t → b (t+p) = !(b t)) :
    ∀ t, S+p+1 ≤ t → c t = true ∧ d (t+1) = !(b t) := by
  have hit : ∃ t, S ≤ t ∧ t ≤ S+p ∧ b t = true := by
    cases h : b S with
    | true => exact ⟨S, by omega, by omega, h⟩
    | false => exact ⟨S+p, by omega, by omega, by rw [opposite S (by omega), h]; rfl⟩
  obtain ⟨first, start, before, black⟩ := hit
  have stay : ∀ n, c (first+1+n) = true := by
    intro n
    induction n with
    | zero => rw [Nat.add_zero, updateBlack, white first start, black]; rfl
    | succ n ih =>
      rw [show first+1+(n+1)=first+1+n+1 by omega, updateBlack, white _ (by omega), ih]
      cases b (first+1+n) <;> rfl
  intro t on
  have solid := stay (t-(first+1))
  rw [show first+1+(t-(first+1))=t by omega] at solid
  refine ⟨solid, ?_⟩
  rw [updateComplement, solid]
  cases b t <;> rfl

theorem all_rows {x : Int → Bool} {e : Int} {J S p : Nat} (h : Doubles x e J S p) :
    (∀ t, S+p+1 ≤ t → Ld x e (J+2) t = true) ∧
    (∀ t, S+p+1 ≤ t → Ld x e (J+3) (t+1) = !(Ld x e (J+1) t)) := by
  have lemma := post_white_complement (fun t => Ld_step (x:=x) (lo:=e) J t)
    (fun t => by simpa [Nat.add_assoc] using Ld_step (x:=x) (lo:=e) (J+1) t) h.1 h.2
  exact ⟨fun t ht => (lemma t ht).1, fun t ht => (lemma t ht).2⟩

open Rule30Diagonals Rule30LeftUnbounded

/-- The two time-domain clauses of the kit's post-white theorem are instances. -/
theorem original_clock_clauses (p j S : Nat) (hp : 0 < p)
    (white : ∀ t, S ≤ t → D (j+1) t = false)
    (anti : ∀ t, S ≤ t → D (j+2) (t+p) = !(D (j+2) t)) :
    ∀ t, S+2*p ≤ t → D (j+3) t = true ∧ D (j+4) (t+1) = !(D (j+2) t) := by
  have lemma := post_white_complement (fun t => by simpa [Nat.add_assoc] using D_step (j+1) t)
    (fun t => by simpa [Nat.add_assoc] using D_step (j+2) t) white anti
  exact fun t ht => lemma t (by omega)

open Rule30P2Bridge

/-- The black-positive convention is the negative of the kit's signed sum. -/
theorem black_total_via_signedSum (f : Nat → Bool) (n : Nat) :
    2 * (blackCountFor f n : Int) - n = sumTo (fun t => spinValP2 (f t)) n := by
  have identify : sumTo (fun t => spinValP2 (f t)) n = sumTo (fun t => (-1) * z f t) n := by
    apply sumTo_congr
    intro i _
    unfold z sign spinValP2
    cases f i <;> decide
  rw [identify, sumTo_mul_left, ← S, signedSum_eq, blackCountFor_eq_ones]
  omega

end Ruliology.CellularAutomata.S59Review

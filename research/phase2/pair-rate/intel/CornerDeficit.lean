import CubeBoundary

/-! Each two-dimensional face with precisely three points in a word fibre
contributes a factor 27/16 to the edge-isoperimetric deficit. Choose the
two free coordinates last in each branch of the cube enumeration. -/
namespace CornerDeficit
open CubeBoundary (Fibre Table total factors)

def triples : {n : Nat} → Fibre n → Nat
  | 0, _ => 0
  | 1, _ => 0
  | 2, a => (decide (a.mass = 3)).toNat
  | _+3, .fork l r => triples l + triples r

private theorem face (a : Fibre 2) :
    2^a.edges * 27^(triples a) ≤ a.mass^a.mass * 16^(triples a) := by
  cases a with
  | fork a b =>
    cases a with
    | fork a b' =>
      cases b with
      | fork c d =>
        cases a with
        | leaf a =>
          cases b' with
          | leaf b =>
            cases c with
            | leaf c =>
              cases d with
              | leaf d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fibre_deficit {n : Nat} (a : Fibre n) :
    2^a.edges * 27^(triples a) ≤ a.mass^a.mass * 16^(triples a) := by
  induction a with
  | leaf b => cases b <;> decide
  | @fork k l r hl hr =>
    cases k with
    | zero => simpa [triples] using Fibre.edge_isoperimetric (.fork l r)
    | succ k =>
      cases k with
      | zero => exact face (.fork l r)
      | succ k =>
        have bounds := Fibre.mass_inter l r
        have cross : 2*(l.inter r).mass ≤ 2*min l.mass r.mass := by omega
        have combine := Nat.mul_le_mul (Nat.mul_le_mul hl hr)
          (Nat.pow_le_pow_right (by decide : 0<2) cross)
        have merged := Nat.mul_le_mul_right (16^(triples l) * 16^(triples r))
          (CubeBoundary.merge l.mass r.mass)
        change 2^(l.edges+r.edges+2*(l.inter r).mass) * 27^(triples l+triples r)
          ≤ (l.mass+r.mass)^(l.mass+r.mass) * 16^(triples l+triples r)
        rw [Nat.pow_add 2, Nat.pow_add 2, Nat.pow_add 27, Nat.pow_add 16]
        apply Nat.le_trans _ merged
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combine

/-- Multiply the face deficits over all physical output words. -/
theorem word_deficit {n : Nat} (T : Table n) (k : Nat) :
    2^(total k (fun i => (T.fibre i).edges)) *
       27^(total k (fun i => triples (T.fibre i))) ≤
    factors k (fun i => (T.fibre i).mass ^ (T.fibre i).mass) *
       16^(total k (fun i => triples (T.fibre i))) := by
  induction k with
  | zero => simp [total,factors]
  | succ k ih =>
    simp only [total,factors,Nat.pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using Nat.mul_le_mul ih (fibre_deficit (T.fibre k))

end CornerDeficit

import ValidJoin45a

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ProtocolRecords
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial encodeColumns42

/-- ADDED weights-degree premise. Each lane agrees, on length-ten points,
with the multilinear polynomial whose Boolean evaluations are `weights l`.
No equality with the emitted selected-mask weights is required. -/
def WeightsDegree45 (w : Fin 29 → List QM31Exact → QM31Exact) : Prop :=
  ∃ weights : Columns QM31Exact 10, ∀ point, point.length = 10 →
    ∀ l, w l point = mle (weights l) point

def maskLine45 (weights columns : Columns QM31Exact 10)
    (coord : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  ∑ l : Fin 29, lanePolynomial (encodeColumns42 weights) (fun i => coord i.val) l *
    lanePolynomial (encodeColumns42 columns) (fun i => coord i.val) l

theorem mask_line_degree45 (weights columns : Columns QM31Exact 10)
    (b : Nat → QM31Exact) (j : Fin 10) :
    (maskLine45 weights columns (selectorLine b j.val)).natDegree ≤ 2 := by
  unfold maskLine45
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l _
  rw [selectorLine_coordinate]
  have hw : (lanePolynomial (encodeColumns42 weights) (coordinatePolynomial (fun i => b i.val) j) l).natDegree ≤ 1 :=
    by unfold lanePolynomial; exact mle_line_degree _ _ j
  have hc : (lanePolynomial (encodeColumns42 columns) (coordinatePolynomial (fun i => b i.val) j) l).natDegree ≤ 1 :=
    by unfold lanePolynomial; exact mle_line_degree _ _ j
  exact Polynomial.natDegree_mul_le.trans (by omega)

theorem mask_line_eval45 (weights columns : Columns QM31Exact 10)
    (w : Fin 29 → List QM31Exact → QM31Exact)
    (added_weights45 : ∀ point, point.length = 10 → ∀ l, w l point = mle (weights l) point)
    (point : List QM31Exact) (hlen : point.length = 10)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) :
    (maskLine45 weights columns coord).eval x = mask w columns point := by
  unfold maskLine45 mask
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.eval_mul, lane_encoding42 weights _ point x hc l,
    lane_encoding42 columns _ point x hc l, added_weights45 point hlen l]

def extraLine45 (dc : Column QM31Exact 10 →ₗ[QM31Exact] Vec QM31Exact 56)
    (v : Column QM31Exact 10) (coord : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  ∑ i : Fin 28, (C (dc v ⟨i.val, by omega⟩) * (coord 8)^i.val +
    C (dc v ⟨28+i.val, by omega⟩) * (coord 9)^i.val)

theorem extra_line_degree45 (dc : Column QM31Exact 10 →ₗ[QM31Exact] Vec QM31Exact 56)
    (v : Column QM31Exact 10) (b : Nat → QM31Exact) (j : Fin 10) :
    (extraLine45 dc v (selectorLine b j.val)).natDegree ≤ 27 := by
  have hcoord (k : Nat) : (selectorLine b j.val k).natDegree ≤ 1 := by
    unfold selectorLine
    split_ifs <;> simp
  have hterm (a : QM31Exact) (k : Nat) (i : Fin 28) :
      (C a * (selectorLine b j.val k)^i.val).natDegree ≤ 27 := by
    apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_C, zero_add]
    apply (Polynomial.natDegree_pow_le).trans
    have hi := i.isLt
    have h : i.val * (selectorLine b j.val k).natDegree ≤ i.val := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left i.val (hcoord k)
    exact h.trans (by omega)
  unfold extraLine45
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (hterm _ 8 i) (hterm _ 9 i))

#print axioms mask_line_degree45
#print axioms mask_line_eval45
#print axioms extra_line_degree45
end I3

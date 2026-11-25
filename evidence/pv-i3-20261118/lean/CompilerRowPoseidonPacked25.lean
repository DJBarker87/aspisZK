import CompilerRowPoseidonEval25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem packedExternal_eval25 (q : Nat → Polynomial QM31Exact) (group : Nat) (hg : group < 4) (x : QM31Exact) :
    (packedExternalPolynomial q group).eval x =
      towerPack4 (poseidonExternal (fun i => (q i).eval x) (4 * group))
        (poseidonExternal (fun i => (q i).eval x) (4 * group + 1))
        (poseidonExternal (fun i => (q i).eval x) (4 * group + 2))
        (poseidonExternal (fun i => (q i).eval x) (4 * group + 3)) := by
  unfold packedExternalPolynomial packedGroupPolynomial packedLocalPolynomial
  simp only [Fin.sum_univ_four, Polynomial.eval_add, towerPackPolynomial_eval, externalMatrixRow_eval]
  unfold poseidonExternal poseidonMix towerPack4
  rcases (by omega : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3) with rfl | rfl | rfl | rfl <;>
  · simp (disch := omega) only [mg_touched25]
    simp only [externalMatrixRow]
    norm_num
    ring

end I3

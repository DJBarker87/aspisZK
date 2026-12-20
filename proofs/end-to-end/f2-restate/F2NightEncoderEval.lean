import F2NightEvalFold
import GSRuntimeInitialDistanceEncoderBridge
import InitialForwardEncoderBaseV9

/-! Size bound and metered evaluation for the exact initial runtime encoder. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisV5FriCircleEncoderDistance

private theorem coefficientSize_le {R : Type} [Semiring R] (p : CPolynomial R) :
    p.val.size ≤ p.natDegree + 1 := by
  unfold CPolynomial.natDegree
  cases p.val.size with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_refl _

theorem initialCoefficientSize_le (m : InitialMessage WideExact) :
    (encodeInitialC m).val.size ≤ 1025 := by
  refine (coefficientSize_le (encodeInitialC m)).trans ?_
  rw [CPolynomial.natDegree_toPoly, encodeInitialC_toPoly]
  exact Nat.add_le_add_right (circleNumerator_natDegree_le _ _) 1

def initialEncoderEvalSteps (m : InitialMessage WideExact) (i : Fin 1048576) :
    WideExact × Nat :=
  let x := initialRuntimePoint i
  let ev := evalFoldSteps (RingHom.id WideExact) x (encodeInitialC m).val
  (((1 + x ^ 2) ^ 512)⁻¹ * ev.1, ev.2)

theorem initialEncoderEvalSteps_exact (m : InitialMessage WideExact) (i : Fin 1048576) :
    initialEncoderEvalSteps m i = (initialRuntimeEncoder m i, (encodeInitialC m).val.size) := by
  simp only [initialEncoderEvalSteps, initialRuntimeEncoder, evalFoldSteps_exact,
    CPolynomial.Raw.eval₂, CPolynomial.eval, RingHom.id_apply]

theorem initialEncoderEvalSteps_le (m : InitialMessage WideExact) (i : Fin 1048576) :
    (initialEncoderEvalSteps m i).2 ≤ 1025 := by
  rw [initialEncoderEvalSteps_exact]
  exact initialCoefficientSize_le m

#print axioms initialCoefficientSize_le
#print axioms initialEncoderEvalSteps_exact
#print axioms initialEncoderEvalSteps_le

end AspisE2E.F2Night

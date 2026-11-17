import AspisPinnedFinalInitial
import AspisPinnedArithmeticFinal00
import AspisPinnedArithmeticFinal01
import AspisPinnedArithmeticFinal02
import AspisPinnedArithmeticFinal03
import AspisPinnedArithmeticFinal04
import AspisPinnedArithmeticFinal05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisFuture.StageD AspisR1
def FinalRounds := [(Final00Point,Final00Constant,Final00Quadratic),(Final01Point,Final01Constant,Final01Quadratic),(Final02Point,Final02Constant,Final02Quadratic),(Final03Point,Final03Constant,Final03Quadratic),(Final04Point,Final04Constant,Final04Quadratic),(Final05Point,Final05Constant,Final05Quadratic)]
theorem FinalRoundsLength : FinalRounds.length = 6 := by rfl
attribute [local irreducible] nextClaim
theorem FinalClaimValue : finalClaim LiteralOpeningView.eK FinalRounds FinalInitial = Final05Result := by
  unfold FinalRounds
  rw [show FinalInitial = Final00Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final00Point,Final00Constant,Final00Quadratic) = Final00Result from Final00Update]
  rw [show Final00Result = Final01Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final01Point,Final01Constant,Final01Quadratic) = Final01Result from Final01Update]
  rw [show Final01Result = Final02Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final02Point,Final02Constant,Final02Quadratic) = Final02Result from Final02Update]
  rw [show Final02Result = Final03Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final03Point,Final03Constant,Final03Quadratic) = Final03Result from Final03Update]
  rw [show Final03Result = Final04Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final04Point,Final04Constant,Final04Quadratic) = Final04Result from Final04Update]
  rw [show Final04Result = Final05Claim from rfl]
  rw [finalClaim]
  rw [show nextClaim LiteralOpeningView.eK _ (Final05Point,Final05Constant,Final05Quadratic) = Final05Result from Final05Update]
  rw [finalClaim]
#print axioms FinalRoundsLength
#print axioms FinalClaimValue
end AspisRefine.PinnedArithmetic

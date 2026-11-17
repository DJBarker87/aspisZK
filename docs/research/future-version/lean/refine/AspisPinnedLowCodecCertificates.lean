import AspisHonestCompactValues
import AspisPinnedArithmeticCertificates

/-! Literal tower-coordinate projection before byte reduction. This removes
wide-field instance reduction from every bounded compact coefficient read. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisV8R15.ExactTowerBase

theorem compact_low_coordinates (v : SemanticCoefficientCodec.LowWide) :
    HonestCompactValues.compactLow v = ExactLeafFieldCodec.encodeQM31 v.val.re := by rfl

theorem encode_qm31_coordinates (a b c d : M31Exact) :
    ExactLeafFieldCodec.encodeQM31 ⟨⟨a,b⟩,⟨c,d⟩⟩ =
      ExactLeafFieldCodec.encodeM31 a ++ ExactLeafFieldCodec.encodeM31 b ++
        ExactLeafFieldCodec.encodeM31 c ++ ExactLeafFieldCodec.encodeM31 d := by rfl

#print axioms compact_low_coordinates
#print axioms encode_qm31_coordinates
end AspisRefine.PinnedArithmetic

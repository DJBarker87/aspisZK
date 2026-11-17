import AspisPinnedLowCodecCertificates
import R1CircleRecordCodec

/-! Concatenation bridge for compact low-field claim records. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1

theorem compact_values_append {m n : Nat}
    (a : Fin m → SemanticCoefficientCodec.LowWide) (b : Fin n → SemanticCoefficientCodec.LowWide) :
    HonestCompactValues.compactValues (Fin.append a b) =
      HonestCompactValues.compactValues a ++ HonestCompactValues.compactValues b := by
  simp only [HonestCompactValues.compactValues,FixedWidthDecoder.encode,
    List.ofFn_fin_append,List.flatMap_append]

#print axioms compact_values_append
end AspisRefine.PinnedArithmetic

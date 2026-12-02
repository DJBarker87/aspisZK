import GuardModelSemanticCoefficient
import GuardModelDefs

/-! The authored model's semantic power cell is exactly the coefficient of
the source polynomial. This does not identify arbitrary public c.w with the
source weight table, or supply the complete early/source projection. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 Polynomial PTOP.GuardBridgeEarlyPolynomialCore
set_option maxRecDepth 2048

theorem fixed_polyCoefficient {Ch : Type} (c : Public Ch) (lane row round k : Nat) :
    polyCoefficient c lane row round k =
      (linearPower (semanticLinear c lane row round) (semanticWeight lane round) (exponent lane) +
        C (if lane=27 then (1:QM31) else 0)).coeff k := by
  rw [linearPower_add_constant_coeff]
  unfold polyCoefficient powerCoefficient
  by_cases hl : lane=27 <;> by_cases hk : k=0 <;> simp [hl,hk]

#print axioms fixed_polyCoefficient
end PTOP.GuardModel

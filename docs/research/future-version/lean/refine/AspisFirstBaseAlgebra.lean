import AspisFirstBaseQuery
import AspisFirstCoefficientsArithmetic

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstBaseQuarterTerm (q : Array U8 480#usize)
    (coeff : Array aspis_core.field.QM31 4#usize) (a : Fin 26) (b : Fin 4) : QM31Exact :=
  ⟨⟨(firstBaseQueryContribution q coeff a b 0 : M31Exact),(firstBaseQueryContribution q coeff a b 1 : M31Exact)⟩,
    ⟨(firstBaseQueryContribution q coeff a b 2 : M31Exact),(firstBaseQueryContribution q coeff a b 3 : M31Exact)⟩⟩

/-- The four scalar accumulator contributions are exactly the unchanged tower
product. The scan gives canonical input bounds for the signed residues. -/
theorem first_base_term_algebra (q : Array U8 480#usize)
    (coeff : Array aspis_core.field.QM31 4#usize) (scan : FirstBaseScan q)
    (a : Fin 26) (b : Fin 4) :
    firstBaseQuarterTerm q coeff a b = absQM31 (coeff.val[b.val]'(by simp))*
      firstBase (firstSigned ((firstBaseLaneWord q a 0).val : M31Exact)
        ((firstBaseLaneWord q a 1).val : M31Exact) ((firstBaseLaneWord q a 2).val : M31Exact)
        ((firstBaseLaneWord q a 3).val : M31Exact) b) := by
  have hs : (((firstBaseLaneSigned q a).val[b.val]'(by simp)).val : M31Exact) =
      firstSigned ((firstBaseLaneWord q a 0).val : M31Exact)
        ((firstBaseLaneWord q a 1).val : M31Exact) ((firstBaseLaneWord q a 2).val : M31Exact)
        ((firstBaseLaneWord q a 3).val : M31Exact) b :=
    (first_base_signed_refines _ _ _ _ (first_base_scan_bound q scan a 0)
      (first_base_scan_bound q scan a 1) (first_base_scan_bound q scan a 2)
      (first_base_scan_bound q scan a 3) b).2.2
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [firstBaseQuarterTerm,firstBaseQueryContribution,Nat.cast_mul,hs,firstBase,
      absQM31,absCM31,absM31,firstBaseCoefficientLimb,firstQArray,first_widen_word]

#print axioms first_base_term_algebra
end AspisRefine

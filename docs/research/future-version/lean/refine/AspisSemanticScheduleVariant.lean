import AspisSemanticScalarKernel
import R0P.Schedule
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual variant selector setup equals the unchanged schedule model in both cases. -/
theorem initial_variant_selectors_refines (variant : CompiledVariant)
    (h27 h28 h29 : aspis_core.field.QM31)
    (hc27 : CanonQM31 h27) (hc28 : CanonQM31 h28) (hc29 : CanonQM31 h29) :
    ∃ a b c d : aspis_core.field.QM31,
      initial_variant_selectors variant h27 h28 h29 = .ok (a,b,c,d) ∧
      CanonQM31 a ∧ CanonQM31 b ∧ CanonQM31 c ∧ CanonQM31 d ∧
      (absQM31 a,absQM31 b,absQM31 c,absQM31 d) =
        R0P.scheduleVariantSelectors (absVariant variant) (absQM31 h27) (absQM31 h28) (absQM31 h29) := by
  cases variant with
  | PrivateTransfer =>
    obtain ⟨q,hq,cq,eq⟩ := qm31_add_refines h27 h28 hc27 hc28
    refine ⟨h27,aspis_core.field.QM31.ZERO,q,h29,?_,hc27,qm31_zero_canon,cq,hc29,?_⟩
    · simp only [initial_variant_selectors,hq,bind_ok]
    · simp only [R0P.scheduleVariantSelectors,absVariant,absQM31_zero,eq]
  | Withdrawal =>
    obtain ⟨q,hq,cq,eq⟩ := qm31_add_refines h27 h28 hc27 hc28
    obtain ⟨r,hr,cr,er⟩ := qm31_add_refines q h29 cq hc29
    refine ⟨aspis_core.field.QM31.ZERO,r,aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO,
      ?_,qm31_zero_canon,cr,qm31_zero_canon,qm31_zero_canon,?_⟩
    · simp only [initial_variant_selectors,hq,hr,bind_ok]
    · simp only [R0P.scheduleVariantSelectors,absVariant,absQM31_zero,er,eq]

#print axioms initial_variant_selectors_refines
end AspisRefine.Semantic

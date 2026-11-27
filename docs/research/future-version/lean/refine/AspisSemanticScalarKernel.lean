import AspisTowerAddRefine
import R0P.Asset
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def absVariant : CompiledVariant → R0P.Variant
  | .PrivateTransfer => .privateTransfer
  | .Withdrawal => .withdrawal

/-- Exact scalar slots 92 and 93, before four-way packing. All variant and
presence combinations are covered, including absent withdrawal amount. -/
theorem scalar_lanes_refines (variant : CompiledVariant) (present : Bool)
    (input output privateTerm withdrawalTerm : aspis_core.field.QM31)
    (hi : CanonQM31 input) (ho : CanonQM31 output)
    (hp : CanonQM31 privateTerm) (hw : CanonQM31 withdrawalTerm) :
    ∃ out, scalar_lanes variant present input output privateTerm withdrawalTerm = .ok out ∧
      (∀ x ∈ out.val, CanonQM31 x) ∧
      out.val.map absQM31 = R0P.assetScalarLanes (absVariant variant) present
        (absQM31 input) (absQM31 output) (absQM31 privateTerm) (absQM31 withdrawalTerm) := by
  cases variant with
  | PrivateTransfer =>
    obtain ⟨q, hq, hc, he⟩ := qm31_add_refines output privateTerm ho hp
    refine ⟨Array.make 2#usize [input, q], ?_, ?_, ?_⟩
    · simp [scalar_lanes, hq]
    · simp [Array.make, hi, hc]
    · simp [Array.make, R0P.assetScalarLanes, absVariant, he]
  | Withdrawal =>
    cases present with
    | false =>
      refine ⟨Array.make 2#usize [input, output], ?_, ?_, ?_⟩
      · simp [scalar_lanes]
      · simp [Array.make, hi, ho]
      · simp [Array.make, R0P.assetScalarLanes, absVariant]
    | true =>
      obtain ⟨q, hq, hc, he⟩ := qm31_add_refines output withdrawalTerm ho hw
      refine ⟨Array.make 2#usize [input, q], ?_, ?_, ?_⟩
      · simp [scalar_lanes, hq]
      · simp [Array.make, hi, hc]
      · simp [Array.make, R0P.assetScalarLanes, absVariant, he]

#print axioms scalar_lanes_refines
end AspisRefine.Semantic

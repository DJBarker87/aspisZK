import AspisSemanticDigestFact
import AspisSemanticSourceEquation
import AspisDigFactReaders
import AspisDigSourceRelation
import AspisSemanticSourcePublic
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Exact hsem with the landed public digest instantiated; only the copy implementation fact remains. -/
theorem hsem_with_library_digest
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (SemBFact_evaluate_with_selectors : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      ∀ (lambda chi : aspis_core.field.QM31), CanonQM31 lambda → CanonQM31 chi →
      ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource sp a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          sp.transition.live_snapshot.next_pair_index.val (absVariant sp.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
 :
    ∀ mpub parsed,
      Semantic.absPublic pub = .ok (some mpub) →
      AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
      Join.SemEndpoint pub proof H (transcript D X mpub (codecModelBytes proof) parsed H 40) parsed := by
  exact hsem ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
    (semantic_digest_fact ContractMap pub) SemBFact_evaluate_with_selectors

#check @hsem_with_library_digest
#print axioms hsem_with_library_digest
end AspisRefine.Messages
end

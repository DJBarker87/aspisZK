import AspisStage2TransportOCASix
import AspisSemanticHsemDigest

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD

open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal

variable (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
variable
    (SemBFact_evaluate_with_selectors : ∀ (pub : Join.Public) (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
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
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)

include D X SemBFact_evaluate_with_selectors ContractNe ContractMap ContractAny
  ContractUnwrap ContractReserve ContractClone

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem rust_failure_bound_oca_seven_ctx (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (ctx : (Bytes → State) → EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        (ctx (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  rust_failure_bound_oca_six_ctx D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve P Q hq ctx g

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem rust_failure_bound_oca_seven (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (c : EntryContext) (g : Bytes → State) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      Transport.rustFailureMass RustAccepts
        c D P
        (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  rust_failure_bound_oca_six D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve P Q hq c g

/-- Seven endpoint families instantiated with the library-backed semantic digest. -/
theorem deployed_acceptance_oca_seven (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧
      (Transport.ModelAccepts D H input ∨ Bad D X c H input) :=
  deployed_acceptance_oca_six D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (SemBFact_evaluate_with_selectors pub))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve c H runtime accepted

set_option pp.universes true
set_option pp.fullNames true
#check @rust_failure_bound_oca_seven_ctx
#print axioms rust_failure_bound_oca_seven_ctx
#check @rust_failure_bound_oca_seven
#print axioms rust_failure_bound_oca_seven
#check @deployed_acceptance_oca_seven
#print axioms deployed_acceptance_oca_seven
end AspisRefine.Stage2
end

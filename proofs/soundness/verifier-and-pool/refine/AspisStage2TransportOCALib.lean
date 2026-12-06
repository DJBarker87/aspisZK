import AspisStage2TransportOCASeven
import AspisSemBEvaluate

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
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)

include D X ContractNe ContractMap ContractAny
  ContractUnwrap ContractReserve ContractClone

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem rust_failure_bound_oca_lib_ctx (P : Prover) (Q : Nat)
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
  rust_failure_bound_oca_seven_ctx D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone P Q hq ctx g

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem rust_failure_bound_oca_lib (P : Prover) (Q : Nat)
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
  rust_failure_bound_oca_seven D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone P Q hq c g

/-- Rust-level transport with the proved semantic evaluation fact and library contracts. -/
theorem deployed_acceptance_oca_lib (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ∃ out, r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ input, RustAccepts c H input ∧
      (Transport.ModelAccepts D H input ∨ Bad D X c H input) :=
  deployed_acceptance_oca_seven D X
    (fun _ sp _ lambda chi cl cc =>
      SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone c H runtime accepted

set_option pp.universes true
set_option pp.fullNames true
#check @rust_failure_bound_oca_lib_ctx
#print axioms rust_failure_bound_oca_lib_ctx
#check @rust_failure_bound_oca_lib
#print axioms rust_failure_bound_oca_lib
#check @deployed_acceptance_oca_lib
#print axioms deployed_acceptance_oca_lib
#print axioms rust_failure_bound_oca_seven_ctx
#print axioms rust_failure_bound_oca_seven
#print axioms deployed_acceptance_oca_seven
end AspisRefine.Stage2
end

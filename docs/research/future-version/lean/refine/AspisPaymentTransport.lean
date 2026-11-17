import AspisPaymentResult
import AspisStage2TransportOCALib

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine.Stage2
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

/-- Rust-level bound alternative for the concrete Pool invocation graph.
The collision/model-failure alternative is preserved. -/
theorem concrete_acceptance_transport (dc : DataCells) (lc : LamportCells)
    (instruction : AspisX2.solana_instruction.Instruction)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (returned : AspisX2.InvocationReturnData) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (accepted : ConcreteVerifierAccepts dc lc instruction accounts returned) :
    ∃ owned slot, ∃ (bytes : Array U8 792#usize),
      paymentOwnedEntry (accountsToVerifier dc lc accounts) = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot = .ok (.Ok bytes) ∧
      ∃ input, RustAccepts ⟨instruction.program_id,owned,instruction.data.slice,slot⟩ H input ∧
        (Transport.ModelAccepts D H input ∨ Bad D X ⟨instruction.program_id,owned,instruction.data.slice,slot⟩ H input) := by
  obtain ⟨owned,slot,bytes,resultData,hs,ho,hp,h,hr,hb⟩ := accepted
  exact ⟨owned,slot,bytes,hs,ho,
    deployed_acceptance_oca_lib D X ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone ⟨instruction.program_id,owned,instruction.data.slice,slot⟩ H runtime ⟨bytes,ho⟩⟩

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @concrete_acceptance_transport
#print axioms concrete_acceptance_transport
end AspisRefine.Payment
end

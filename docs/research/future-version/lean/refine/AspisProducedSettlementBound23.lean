import AspisExperimentTrace23

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisRefine.Stage2
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] runContext19 observed

/-- Corrected producer-quantified per-settlement inequality. P, run, tx and
the statement observation are derived, not independently quantified. No
statementImage or inputImage hypothesis. No native trace equality is asserted. -/
theorem produced_settlement_without_extraction_bound23
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21)) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H A).1.length ≤ Q)
    (g : Bytes → State)
    (x : LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
    (invoke : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (rootIndex cpiIndex : Nat)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (enter : Targets.ValidatorEntry)
    (entryReconstruction : Targets.EntryReconstruction dc lc enter)
    (entryBorrowDomain : Targets.EntryBorrowDomain dc lc)
    (execute : Targets.ValidatorExecution)
    (pinnedExecution : ∀ H, Targets.PinnedExecution
      (runContext19 dc lc ((fun H => (eval H A).2.1) H) fallback).program_id execute)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (setterSuffix : ∀ H, Targets.SetterSuffix dc lc
      (runContext19 dc lc ((fun H => (eval H A).2.1) H) fallback).program_id writes setWrites)
    (imageHash : solana_pubkey.Pubkey → U64 → String)
    (idImage : ∀ H, (settlementPayout22 atom invoke rollback (fun H => (eval H A).2.1) (fun H => (eval H A).2.2) (fun H => (contextInput23 defaultInput (runContext19 dc lc (eval H A).2.1 fallback)).statement) vault rootIndex cpiIndex) H x amount destination → Targets.VerifierImageAt imageHash
      (runContext19 dc lc ((fun H => (eval H A).2.1) H) fallback).program_id ((fun H => (eval H A).2.1) H).slot)
    (computeUnits : (Bytes → State) → Nat) (computeBudget : Nat)
    (cu : ∀ H, (settlementPayout22 atom invoke rollback (fun H => (eval H A).2.1) (fun H => (eval H A).2.2) (fun H => (contextInput23 defaultInput (runContext19 dc lc (eval H A).2.1 fallback)).statement) vault rootIndex cpiIndex) H x amount destination → computeUnits H ≤ computeBudget)
    (runtimeDigest : ∀ H, (settlementPayout22 atom invoke rollback (fun H => (eval H A).2.1) (fun H => (eval H A).2.2) (fun H => (contextInput23 defaultInput (runContext19 dc lc (eval H A).2.1 fallback)).statement) vault rootIndex cpiIndex) H x amount destination →
      AspisContracts.RuntimeSha256Value.digest H)
 :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit (producingProver23 dc lc fallback defaultInput A))} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (payWithoutExtraction19 (settlementPayout22 atom invoke rollback (fun H => (eval H A).2.1) (fun H => (eval H A).2.2) (fun H => (contextInput23 defaultInput (runContext19 dc lc (eval H A).2.1 fallback)).statement) vault rootIndex cpiIndex) D (producingProver23 dc lc fallback defaultInput A)
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit (producingProver23 dc lc fallback defaultInput A))) H g)
          x amount destination coins))) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 + poolJoinLoss19 := by
  apply settlement_payout_without_extraction_bound22 D X ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone
    (producingProver23 dc lc fallback defaultInput A) Q
    (fun H => by rw [producer_history23]; exact hq H) g x amount destination
    (fun H => (eval H A).2.1) fallback (fun H => (eval H A).2.2)
    atom invoke rollback
    (fun H => (contextInput23 defaultInput (runContext19 dc lc (eval H A).2.1 fallback)).statement)
    vault rootIndex cpiIndex keyBytes dc lc response boundary eqContract neContract
    enter entryReconstruction entryBorrowDomain execute pinnedExecution writes form6
    setWrites form5 setterSuffix imageHash idImage computeUnits computeBudget cu
  · intro H paid
    exact producer_statementImage23 dc lc fallback defaultInput A H x paid.2.2.1
  · exact runtimeDigest
  · intro H o paid ho
    exact producer_inputImage23 D X ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone dc lc fallback defaultInput A H (runtimeDigest H paid) o ho

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @produced_settlement_without_extraction_bound23
#print axioms produced_settlement_without_extraction_bound23
end AspisRefine.Payment
end

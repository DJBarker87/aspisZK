import AspisPaymentFailureBound19
import AspisPaymentPhysicalEvent19
import AspisPaymentReleaseRows19
import AspisPaymentProcess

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

/-- One inequality for committed physical payout (amount,destination) for
statement x with no witness extracted in the SAME recorded experiment.
All runtime, deployment, compute and experiment-image hypotheses are printed
in full below. In particular payoutEntry, payoutFields, statementImage and
inputImage are open observation/refinement rows, not cryptographic errors.
This is conditional composition, not evidence that those rows hold at release.
The source theorem does not establish custody, campaign security or availability. -/
theorem physical_payout_without_extraction_bound19
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (g : Bytes → State)
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (x : LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (run : (Bytes → State) → PaymentRun19) (fallback : EntryContext)
    (dc : DataCells) (lc : LamportCells) (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (enter : Targets.ValidatorEntry)
    (entryReconstruction : Targets.EntryReconstruction dc lc enter)
    (entryBorrowDomain : Targets.EntryBorrowDomain dc lc)
    (execute : Targets.ValidatorExecution)
    (pinnedExecution : ∀ H, Targets.PinnedExecution
      (runContext19 dc lc (run H) fallback).program_id execute)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (setterSuffix : ∀ H, Targets.SetterSuffix dc lc
      (runContext19 dc lc (run H) fallback).program_id writes setWrites)
    (imageHash : solana_pubkey.Pubkey → U64 → String)
    (idImage : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → Targets.VerifierImageAt imageHash
      (runContext19 dc lc (run H) fallback).program_id (run H).slot)
    (computeUnits : (Bytes → State) → Nat) (computeBudget : Nat)
    (cu : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → computeUnits H ≤ computeBudget)
    (cellBytes : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (s2Borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (s2Deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (poolBorrow : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
        (fun key => (before H key).copied_data.deref))
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : AspisX2.SignedCopyOneSemantics)
    (createPost : AspisX2.SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (verifierPost : AspisX2.InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (AspisRefine.Pool.verifierInvocation (ConcreteVerifierAccepts dc lc) response) verifierPost)
    (settleExecute : AspisX2.SignedCopyTwoSemantics)
    (settlementPost : AspisX2.SignedInvocationPostState)
    (settleBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo settleExecute)
    (settleVisible : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData settleExecute
      (AspisRefine.Pool.physicalPostData settlementPost state))
    (settleFrame : AspisContracts.RuntimeCpi.poolFrame settleExecute settlementPost)
    (writePost : AspisX2.WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (poolExecute : (Bytes → State) → Result
      (core.result.Result Unit AspisX2.solana_program_error.ProgramError × AspisX2.processor.SolanaPoolCpiRuntimeV1))
    (poolPinnedExecution : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      poolExecute H = AspisX2.pair_forest.process_pair_forest_terminal_v1
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        (run H).program (run H).accounts (run H).data (run H).slot (run H).rent (run H).before)
    (filteredBoundaryAt : ∀ H, Targets.FilteredBoundaryAt dc lc
      (runContext19 dc lc (run H) fallback).program_id response)
    (sharedIdentity : solana_pubkey.Pubkey → AspisX2.aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → AspisX2.vault.VaultBumpHintsV1)
    (masterFallback : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (directoryPolicy : ∀ H inputs master vh,
      AspisX2.pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data =
        .ok (.Ok inputs) →
      Slice.index_usize (run H).accounts 0#usize = .ok master →
      AspisX2.pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      AspisRefine.Pool.DirectoryPolicyAt sharedIdentity
        (fun key => (AspisRefine.Pool.masterDirectory
          (fun key => (before H key).copied_data.deref) masterFallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (deployed : String → Prop)
    (creates changes : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
    (preexists : solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop)
    (poolHistoryCreation : ∀ H, Targets.PoolHistoryCreation19 (run H).program deployed creates)
    (poolHistoryAuthority : Targets.PoolHistoryAuthority19 deployed changes)
    (poolHistoryPrestate : ∀ H, Targets.PoolHistoryPrestate19 (run H).program preexists)
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trustedPoolAuthority : solana_pubkey.Pubkey → Bool)
    (poolUpgradeAuthority : ∀ H, Targets.PoolUpgradeAuthority19 authorityAt trustedPoolAuthority (run H).program)
    (poolImageAt : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      Targets.PoolImageAt19 imageHash (run H).program (run H).slot)
    (payoutEntry : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → HandlerSuccess19 (run H))
    (payoutFields : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → ∃ inputs pub,
      AspisX2.pair_forest.load_terminal_inputs_v1
        (run H).program (run H).accounts (run H).data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      pub.amount.val = amount ∧ pub.destination_token_account = destination)
    (statementImage : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination → (eval H P).2.statement = x)
    (runtimeDigest : ∀ H, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      AspisContracts.RuntimeSha256Value.digest H)
    (inputImage : ∀ H o, (physicalPayout19 committed statementAt vault before after) H x amount destination →
      observed (AspisRefine.dig H) (runContext19 dc lc (run H) fallback) = .ok (.Ok o) →
      InputImage o.2.1 o.2.2.1 (eval H P).2) :
    mean (fun H : {q // q ∈ LengthDomain.domain (LengthDomain.lengthLimit P)} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (payWithoutExtraction19 (physicalPayout19 committed statementAt vault before after) D P
          (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)
          x amount destination coins))) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 + poolJoinLoss19 := by
  exact payout_without_extraction_bound19 D X ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone P Q hq g
    (physicalPayout19 committed statementAt vault before after) x amount destination
    run fallback dc lc response boundary eqContract neContract enter entryReconstruction
    entryBorrowDomain execute pinnedExecution writes form6 setWrites form5 setterSuffix
    imageHash idImage computeUnits computeBudget cu payoutEntry payoutFields statementImage
    runtimeDigest inputImage

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @physical_payout_without_extraction_bound19
#print axioms physical_payout_without_extraction_bound19
end AspisRefine.Payment
end

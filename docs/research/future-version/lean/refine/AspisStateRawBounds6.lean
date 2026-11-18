import AspisStateRawInitializeBounds6
import AspisStateRawCheckpointJoin6
import AspisStateRawDepositJoin6

/-! F3 on one raw complete frame. Every numeric bound is derived from that
frame's computed source log. No observation-carrier bridge, assumed retained
length, stage SDK snapshot, or whole-handler preservation premise is used.
F4 target exclusion and the marker/sequence theorem remain separate. -/
noncomputable section
namespace AspisRefine.State.RawBounds6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Source composition for the actual four handlers. The ASQ8 branch cites
STATE round 9's accepted terminal theorem unchanged. -/
theorem all_source_bounds6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (tokenExecute : SignedCopyTwoSemantics)
    (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
    (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (kind : HandlerKind) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (source : SourceLog solana pool accounts kind log) :
    AllWriteBounds9 u s v w before log := by
  cases source with
  | «initialize» data rent r a log h =>
    exact AspisRefine.State.RawInitialize6.initialize_computed_bounds6 eqRow clone builders metas transfer
      u s v w ur sr ownerFrame unsignedCopy ownerVisible writeBoundary before borrow pool accounts data rent r a log h
  | checkpoint data rent r a log h =>
    exact AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6 eqRow clone builders transfer
      createExecute createBoundary u s v w ur sr createFrame createVisible writeBoundary before borrow pool accounts
      data rent r a log h
  | deposit data rent r a log h =>
    exact AspisRefine.State.RawDeposit6.deposit_computed_bounds6 eqRow clone builders metas transfer createExecute
      createBoundary u s v w ur sr createFrame unsignedCopy createVisible writeBoundary before borrow pool accounts
      data rent r a log h
  | terminal data slot rent r a log h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bounds⟩ := terminal_computed_write_bounds9 eqRow clone metas createExecute
      createBoundary u s createVisible createMeta allocateMeta assignMeta transfer ur sr createFrame invoke v
      verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame w writeBoundary before borrow pool accounts
      data slot rent r a log h
    exact bounds

/-- The SAME successful raw Pool constructor supplies source inputs, success,
computed log and physical endpoint. For every actual source WRITE split, its
bounds use the fold of the exact prefix; the suffix equation uses that SAME
predecessor. Completeness/faithfulness/outcome are the unchanged adopted rows. -/
theorem f3_same_frame6
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (tokenExecute : SignedCopyTwoSemantics)
    (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
    (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧
      after = fold u s v w before log ∧ AllWriteBounds9 u s v w before log ∧
      ∀ prior tail account start stop bytes answer,
        log = prior ++ .WRITE account start stop bytes answer :: tail →
        after = fold u s v w
          (w account start stop bytes (fold u s v w before prior)) tail := by
  obtain ⟨_,log,computed⟩ := outcome program rfl
  obtain ⟨kind,source⟩ := AspisRefine.State.RawSource4.process_source4 pool accounts ix.data.slice log computed
  have endpoint : after = fold u s v w before log := faithful rfl log computed
  have bounds := all_source_bounds6 eqRow clone builders metas createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool accounts kind log source
  refine ⟨complete.2.1,kind,log,computed,source,endpoint,bounds,?_⟩
  intro prior tail account start stop bytes answer split
  rw [endpoint,split]
  exact AspisRefine.State.RawWriteStage5.write_position5 u s v w before prior tail account start stop bytes answer

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_bounds6
#check @f3_same_frame6
#print axioms all_source_bounds6
#print axioms f3_same_frame6
end AspisRefine.State.RawBounds6
end

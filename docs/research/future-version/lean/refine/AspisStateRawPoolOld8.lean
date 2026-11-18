import AspisStateRawPoolFields8
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem old_same_frame8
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
      (.call ix accounts signers before after true body))
    (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
    (signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds))
    (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v)
    (system : solana_pubkey.Pubkey) (poolDistinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧ after = fold u s v w before log ∧
      (∀ key nf, RawDesign1.Recorded1 pool before key nf → RawDesign1.Recorded1 pool after key nf) := by
  obtain ⟨raw,kind,log,computed,source,endpoint,bounds,frames⟩ :=
    RawTargets7.f4_same_frame7 eqRow clone builders metas createMeta allocateMeta assignMeta transfer
      createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible
      invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow
      pool writes exec ix program accounts signers after body complete outcome faithful system systemId entryOwner
  have owners := Initialize11.entry_owner_compat11 accounts
    (.call ix accounts signers before after true body) entryOwner
  have targets := RawTargets7.all_source_targets7 eqRow before borrow pool system accounts owners systemId
    solana kind log source
  refine ⟨raw,kind,log,computed,source,endpoint,?_⟩
  intro key nf old
  have marker := RawDesign1.recorded_existing1 pool before key nf old
  have shape := all_source_scope8 eqRow metas before borrow pool system systemId poolDistinct accounts owners
    kind log source key marker
  have excluded (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
      (answer : core.result.Result Unit solana_program_error.ProgramError) (member : .WRITE a start stop bytes answer ∈ log) : a.key ≠ key := by
    intro same
    apply targets a start stop bytes answer member
    rwa [same]
  have fields := fold_fields8 u s v w foreign (readonly8_of_existing16 u s unsignedReadonly signedReadonly)
    verifierReadonly writeBoundary systemBuilders pool system systemId poolDistinct key log shape excluded before bounds old.1.1
  apply recorded_of_fields8 pool before after key nf _ old
  rwa [endpoint]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @old_same_frame8
#print axioms old_same_frame8
end AspisRefine.State.RawPool8
end

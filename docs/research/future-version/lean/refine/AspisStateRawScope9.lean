import AspisStateRawWithdrawal9

/-! F6: one complete raw successful ASQ8 scope. Admission/address witnesses
come from the pinned source; the endpoint record reuses F5, including the
P1-ACC owner/208 conjunction and emitted codec decode. F7 remains next. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem f6_same_frame9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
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
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame (verifierInvocation VerifierAccepts response) v)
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
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u)
    (signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds))
    (verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v)
    (system : solana_pubkey.Pubkey) (poolDistinct : pool ≠ system)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    exec ix before = some after ∧
    (∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key ∧
      RawDesign1.Recorded1 pool after account.key nf ∧
      ((∃ pub, inputs.request.public = .PrivateTransfer pub) ∨
       (∃ pub, inputs.request.public = .Withdrawal pub ∧
         RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) account.key pub.nullifier))) ∧
    (∀ key nf, RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) key nf →
      ¬ Occupied pool before key ∧ RawDesign1.Recorded1 pool after key nf ∧
        ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧ Address9 pool master.key nf key) := by
  obtain ⟨raw,old,terminal⟩ := RawPool8.f5_same_frame8 eqRow clone builders metas createMeta allocateMeta
    assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy
    createFrame createVisible VerifierAccepts response verifierBoundary verifierFrame tokenExecute
    tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers
    after body complete outcome faithful sliceEq sliceNe systemBuilders foreign unsignedReadonly
    signedReadonly verifierReadonly system poolDistinct systemId entryOwner
  obtain ⟨selected,allSelected⟩ := terminal tag
  obtain ⟨inputs,layout,account,nf,master,load,plan,index,nullifier,masterIndex,admission,address⟩ :=
    raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have recorded := allSelected inputs layout account nf load plan index nullifier
  refine ⟨raw,⟨inputs,layout,account,nf,master,load,plan,index,nullifier,masterIndex,admission,address,recorded,?_⟩,?_⟩
  · exact loaded_withdrawal9 pool ix accounts signers before after body program tag inputs layout account load plan index
  · intro key n withdrawal
    obtain ⟨admitted,master,mi,address⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix accounts signers
      before after body outcome entryOwner borrow key n withdrawal
    obtain ⟨_,_,i,p,l,a,hl,hp,hn,hplan,ha,hkey⟩ := withdrawal
    have requestNullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier i.request.public = .ok n := by
      rw [hp]
      simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] using congrArg Result.ok hn
    have record := allSelected i l a n hl hplan ha requestNullifier
    rw [hkey] at record
    exact ⟨admitted,record,master,mi,address⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f6_same_frame9
#print axioms f6_same_frame9
end AspisRefine.State.RawAdmission9
end

import AspisStateRawDispatch8
import AspisStateRawMarkerEndpoint8

/-! F5, ONE raw successful top-level Pool scope. The Pool scope is summarized
once by its adopted endpoint; none of its raw children is expanded. F3/F4 and
the source-computed primitive footprints prove preservation, while P1-ACC's
owner/208 conjunction, STATE's last-write provenance and the emitted codec
prove the new selected marker. RR, privacy and deployment are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawPool8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem f5_same_frame8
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
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    (∀ key nf, RawDesign1.Recorded1 pool before key nf → RawDesign1.Recorded1 pool after key nf) ∧
    (ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8] →
      (∃ inputs layout account nf,
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
        pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
        Slice.index_usize accounts layout.marker_index = .ok account ∧
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok nf ∧ RawDesign1.Recorded1 pool after account.key nf) ∧
      (∀ inputs layout account nf,
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) →
        pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) →
        Slice.index_usize accounts layout.marker_index = .ok account →
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
          inputs.request.public = .ok nf → RawDesign1.Recorded1 pool after account.key nf)) := by
  obtain ⟨raw,kind,log,computed,source,endpoint,old⟩ := old_same_frame8 eqRow clone builders metas
    createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible
    unsignedCopy createFrame createVisible (verifierInvocation VerifierAccepts response) verifierBoundary verifierFrame
    tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers
    after body complete outcome faithful systemBuilders foreign unsignedReadonly signedReadonly verifierReadonly
    system poolDistinct systemId entryOwner
  refine ⟨raw,old,?_⟩
  intro tag
  obtain ⟨slot,rent,runSource⟩ := terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  obtain ⟨inputs,layout,account,nf,load,plan,index,nullifier,recorded⟩ := RawMarker8.new_endpoint8
    eqRow clone metas createExecute createBoundary u s createVisible createMeta allocateMeta assignMeta transfer
    ur sr createFrame VerifierAccepts response v verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame
    w writeBoundary (.call ix accounts signers before after true body) borrow sliceNe pool accounts ix.data.slice
    slot rent () () log runSource endpoint rfl entryOwner
  refine ⟨⟨inputs,layout,account,nf,load,plan,index,nullifier,recorded⟩,?_⟩
  intro inputs' layout' account' nf' load' plan' index' nullifier'
  have sameInputs := core.result.Result.Ok.inj (Result.ok_injective (load.symm.trans load'))
  subst inputs'
  have sameLayout := core.result.Result.Ok.inj (Result.ok_injective (plan.symm.trans plan'))
  subst layout'
  have sameAccount := Result.ok_injective (index.symm.trans index')
  subst account'
  have sameNullifier := Result.ok_injective (nullifier.symm.trans nullifier')
  subst nf'
  exact recorded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f5_same_frame8
#print axioms f5_same_frame8
end AspisRefine.State.RawPool8
end

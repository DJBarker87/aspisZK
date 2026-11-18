import AspisMarkerOwner35X21
import AspisStateRawMarkerSource8
import AspisStateRawMarkerCodec8
noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
theorem new_endpoint8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (endpoint : root.post = fold unsigned signed verifier writePost root.pre out)
    (success : root.RootSuccess)
    (entryOwner : AspisContracts.EntryOwner accounts root) :
    ∃ inputs layout account nf,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf ∧ RawDesign1.Recorded1 program root.post account.key nf := by
  have faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root := by
    intro _ after log computation
    have same := Result.ok_injective (h.symm.trans computation)
    cases same
    exact endpoint
  obtain ⟨sizeLayout,sizeAccount,sizeImage,sizePrior,sizeIndex,sizeLog,preSize,postSize,not209,owned⟩ :=
    MarkerOwner35.root_marker_size eqRow clone metas createExecute createBoundary unsigned signed createVisible
      createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
      root borrow program accounts data slot rent runtime after out h faithful success entryOwner
  obtain ⟨inputs,layout,payload,image,account,prior,load,plan,index,nf,encoded,logLast,writeCall⟩ :=
    source_last8 writePost writeBoundary program accounts data slot rent runtime after out h
  have last := same_last8 sizePrior prior _ _ (sizeLog.symm.trans logLast)
  have fields : sizeAccount = account ∧ Array.to_slice sizeImage = Array.to_slice image := by
    simpa only [Entry.WRITE.injEq,true_and,and_true] using last
  obtain ⟨sameAccount,images⟩ := fields
  subst sizeAccount
  have sameImage : sizeImage = image := by
    apply Aeneas.Std.Array.ext
    simpa only [Array.to_slice,Slice.from_val] using congrArg Slice.val images
  subst sizeImage
  let predecessor := fold unsigned signed verifier writePost root.pre sizePrior
  have lastWrite := AspisRefine.State.marker_last_write writePost writeBoundary predecessor account image preSize writeCall
  have physical : root.post = writePost account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) predecessor := by
    rw [endpoint,sizeLog]
    simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,predecessor]
  have bytes : (root.post account.key).copied_data.deref = Array.to_slice image := by
    apply Slice.ext
    rw [physical]
    simpa only [Array.to_slice,Slice.from_val] using lastWrite.2.2.1
  obtain ⟨decoded,nonzero⟩ := marker_codec8 sliceNe payload image encoded
  refine ⟨inputs,layout,account,payload.nullifier,load,plan,index,nf,⟨⟨owned.1,?_⟩,owned.2,payload,?_,rfl⟩⟩
  · rw [bytes]; exact nonzero
  · rw [bytes]; exact decoded

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @new_endpoint8
#print axioms new_endpoint8
end AspisRefine.State.RawMarker8
end

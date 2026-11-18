import AspisMarkerFullFold33
import contracts.EntryOwner

noncomputable section
namespace AspisRefine.State.MarkerOwner35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.MarkerSize32
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Complete STATE MARKER-SIZE exit owner/208 conjunction under adopted rows.
The 18 November EntryOwner row discharges round 33's displayed equality
using the very same marker index and accounts slice; no source, carrier,
endpoint or log interpretation is changed. The old theorem is retained. -/
theorem root_marker_size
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
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root)
    (success : root.RootSuccess)
    (entryOwner : AspisContracts.EntryOwner accounts root) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost root.pre priorLog account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length ≠ 209 ∧
      ((root.post account.key).copied_owner = program ∧
        (root.post account.key).copied_data.deref.val.length = 208) := by
  obtain ⟨layout,account,image,priorLog,hi,hl,hpre,hlen,hnot209,howner⟩ :=
    AspisRefine.State.MarkerFold33.root_marker_size eqRow clone metas
      createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta
      unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary verifierFrame
      execute boundary frame writePost writeBoundary root borrow program accounts data slot rent
      runtime after out h faithful success
  exact ⟨layout,account,image,priorLog,hi,hl,hpre,hlen,hnot209,
    howner (entryOwner layout.marker_index account hi)⟩

#print root_marker_size
#print axioms root_marker_size
end AspisRefine.State.MarkerOwner35
end

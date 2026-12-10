import E2ETerminalRootAcceptance
import E2ELeafProvenanceInvariant

/-!
# E2EHeadline2Acceptance — Headline 2 with `TerminalRootAppendSound` replaced by verifier-acceptance support

`checkpoint_tree_sequence_invariant_acceptance` is `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant`
with the class predicate `TerminalRootAppendSound env pool masterBytes` replaced by
`TerminalRootAcceptanceSupport dc lc pool env` (extractor output and shared lane bytes for each Pool terminal
root's own forward run).  The conclusion is unchanged.  Current pin only.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

set_option maxHeartbeats 1000000
namespace AspisE2E.LeafProvenance

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore

attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisE2E.TerminalRootAcceptance in
theorem rootClassF16P_mono
    {P Q : InvocationSyscalls7 → Execution21 → Prop} (hPQ : ∀ env r, P env r → Q env r)
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {r : Execution21} (h : RootClassF16P P pool cellBytes cellLamports u s v w lamportPost r) :
    RootClassF16P Q pool cellBytes cellLamports u s v w lamportPost r := by
  cases h with
  | poolRoot env _ hSucc hEp hExtra => exact .poolRoot env _ hSucc hEp (hPQ env _ hExtra)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

theorem txClassF16P_mono
    {P Q : InvocationSyscalls7 → Execution21 → Prop} (hPQ : ∀ env r, P env r → Q env r)
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {t : ObservedTransaction13} (h : TxClassF16P P pool sys cellBytes cellLamports u s v w lamportPost t) :
    TxClassF16P Q pool sys cellBytes cellLamports u s v w lamportPost t := by
  cases h with
  | committed hC hP hT hR => exact .committed hC hP hT (fun r hr => rootClassF16P_mono hPQ (hR r hr))
  | failed hF hRow => exact .failed hF hRow

theorem checkpoint_tree_sequence_invariant_acceptance
    (accD : AspisR1.LiteralByteProtocol.Decoder)
    (accAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (accReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (accDc : DataCells) (accLc : LamportCells) (accResp : InvocationSemantics)
    (accBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts accDc accLc) accResp))
    (accH : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (accRuntime : AspisContracts.RuntimeSha256Value.digest accH)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState)
    (s : SignedInvocationPostState)
    (v : InvocationPostState)
    (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (initTx : ObservedTransaction13)
    (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hSeq : Transactions13 (initTx :: rest) before after)
    (hClean : PreInitClean pool masterBytes before)
    (initRoot : Execution21)
    (initTail : List Execution21)
    (hInitCommitted : initTx.1.committed = true)
    (hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1)
    (hInitInsts : initTx.1.instructions = initRoot :: initTail)
    (hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after)
    (initEnv : InvocationSyscalls7)
    (initIx : solana_instruction.Instruction)
    (initInfos : Slice solana_account_info.AccountInfo)
    (initSg : List solana_pubkey.Pubkey)
    (initB initA : PhysicalAccountState)
    (initOk : Bool)
    (initBody : Execution21)
    (hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody)
    (hInitProg : initIx.program_id = pool)
    (hInitSucc : initRoot.RootSuccess)
    (hInitProc : processAt7 initEnv pool initInfos initIx.data.slice = .ok (.Ok ()))
    (hInitFaith : AspisContracts.RuntimeFaithfulPool33 initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot)
    (hInitBounds : ∀ log, processTraceAt7 initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
      WriteLogInBounds32 u s v w lamportPost initRoot.pre log)
    (hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
    (hInitCopy : ∀ rent log,
      initEnv.rent = .ok (.Ok rent) →
      initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
      InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre)
    (hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master)
    (hInitTailRoots : ∀ r ∈ initTail,
      RootClassF16P (fun env r' => AspisE2E.TerminalRootAcceptance.TerminalRootAcceptanceSupport accDc accLc pool env r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (hRestClass : ∀ t ∈ rest,
      TxClassF16P (fun env r' => AspisE2E.TerminalRootAcceptance.TerminalRootAcceptanceSupport accDc accLc pool env r')
        pool system cellBytes cellLamports u s v w lamportPost t)
    :
    ∀ (i : Nat) (hi : i < (initTx :: rest).length),
      ((initTx :: rest)[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (((initTx :: rest)[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (snap : LeafProvenanceSnapshot pool master masterBytes (initTx :: rest)),
          (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
          snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.snap.checkpointSeq = terminalAnchorSeq inputs.request ∧
          (∀ altLeaves : Fin 8 → List Digest12,
            forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = terminalAnchorRoot inputs.request →
            forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves =
              forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves ∨
            HasCompressionCollision poolCompress) ∧
          (∀ (note : Digest12) (path : Fin 24 → Bool × Digest12),
            merklePathFold poolCompress note 24 path = terminalAnchorRoot inputs.request →
            (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
              ∃ sib, poolCompress note sib = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf ∨
                     poolCompress sib note = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf) ∨
            HasCompressionCollision poolCompress) := by
  have accSound : ∀ env r, AspisE2E.TerminalRootAcceptance.TerminalRootAcceptanceSupport accDc accLc pool env r →
      TerminalRootAppendSound env pool masterBytes r := fun env r h =>
    AspisE2E.TerminalRootAcceptance.terminalRootAppendSound_of_acceptance accD accAny accReserve accDc accLc
      accResp accBoundary eqRow accH accRuntime env pool masterBytes r h
  have rootMono : ∀ {r : Execution21},
      RootClassF16P (fun env r' => AspisE2E.TerminalRootAcceptance.TerminalRootAcceptanceSupport accDc accLc pool env r')
        pool cellBytes cellLamports u s v w lamportPost r →
      RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool cellBytes cellLamports u s v w lamportPost r := fun h => rootClassF16P_mono accSound h
  have txMono : ∀ {t : ObservedTransaction13},
      TxClassF16P (fun env r' => AspisE2E.TerminalRootAcceptance.TerminalRootAcceptanceSupport accDc accLc pool env r')
        pool system cellBytes cellLamports u s v w lamportPost t →
      TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool system cellBytes cellLamports u s v w lamportPost t := fun h => txClassF16P_mono accSound h
  exact checkpoint_tree_sequence_invariant pool token system master masterBytes hMasterBytes eqRow bytesRow boxFromVec clone metas createExecute createBoundary createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary cellBytes carried cellLamports lamportsCarried builders systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow zeroAssign unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary initTx rest before after hSeq hClean initRoot initTail hInitCommitted hInitPreprocess hInitInsts hInitThread initEnv initIx initInfos initSg initB initA initOk initBody hInitEq hInitProg hInitSucc hInitProc hInitFaith hInitBounds hInitMagic hInitCopy hInitMasterKey (fun r hr => rootMono (hInitTailRoots r hr)) (fun t ht => txMono (hRestClass t ht))

#print axioms checkpoint_tree_sequence_invariant_acceptance

end AspisE2E.LeafProvenance
end

import E2EHarvestLane
import E2EHarvestOrder
import E2EHarvestUnique
import E2EHarvestBilling
import E2EHarvestReplay
import E2EPortHM2Src
import E2EPortHM2TermTree
import E2EPortH3Bound

/-!
# E2EPortHM2Bound: `F16SequenceHypsS` without `zeroAssign`, and the two tree-sequence bound theorems

`F16SequenceHypsSZ` is `F16SequenceHypsS` with the field `zeroAssign : ForeignZeroAssignCpi pool u s v` removed; the adopted row enters
through the `poolExtra` predicate of the root classes (`ZRowS`, conjoined with `TerminalRootAppendSoundS`) and, for the initialize root, the field
`hInitZ32` (the row on the `Entry32` log of the initialize root's own run).  `thread21_leaf_provenance_invariant_boundSZ` and
`checkpoint_tree_sequence_invariant_boundSZ` are the statements of the originals with the row versions of the handler lemmas.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F16BoundCorollary.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.LeafProvenance
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
open AspisE2E.CheckpointRoots.PortS AspisE2E.LeafProvenance AspisE2E.LeafProvenance.PortS
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS
variable {sp : TerminalSpec}

private def LeafEventProvenanceBoundS.weakenPrefix {sp : TerminalSpec} {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafEventProvenanceBoundS (sp := sp) pool master masterBytes ts1) :
    LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  ev := p.ev
  hFromRoot := by simpa [List.getElem_append_left p.txLt] using p.hFromRoot


private def LeafProvenanceSnapshotBoundS.weakenPrefix {sp : TerminalSpec} {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes ts1) :
    LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  snap := p.snap
  hLeavesCanon := p.hLeavesCanon
  hLeavesProvenance := fun i leaf hMem => by
    obtain ⟨evP, hOrd, hLane, hPair⟩ := p.hLeavesProvenance i leaf hMem
    exact ⟨evP.weakenPrefix, hOrd, hLane, hPair⟩


-- source proofs/end-to-end/E2EF16BoundCorollary.lean:195-273 (AspisE2E.F16BoundCorollary.F16SequenceHyps)
/-- Exact premises of M-F1-6's `checkpoint_tree_sequence_invariant`
(`E2ELeafProvenanceInvariant.lean:4616-4684`, `codex/e2e-f16-20261209` `b1151deb739`),
bundled with zero extra assumptions. -/
structure F16SequenceHypsSZ (sp : TerminalSpec)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState) : Type where
  hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes
  eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq
  bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes
  boxFromVec : BoxArrayFromVec8 Lane12
  clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
  metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta
  createExecute : SignedCopyOneSemantics
  createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute
  createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable
  allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
  assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
  transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable
  invoke : InvocationSemantics
  verifierBoundary : VRBoundary sp.vr invoke
  carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes
  lamportsCarried : PoolLamportsCarried cellLamports
  builders : SystemBuilders12
  systemId : solana_sdk_ids.system_program.id = .ok system
  tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token
  hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys
  hPoolNeTok : pool ≠ token
  u : InvocationPostState
  s : SignedInvocationPostState
  v : InvocationPostState
  w : WriteDataPostState
  lamportPost : AspisRefine.NativeSol.TransferLamportsPostState
  ownerRow : PoolCpiOwnerWriteRow pool u s v
  unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u
  signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s
  createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s
  verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v
  writeData : AspisContracts.AccountWriteBoundary.poolWriteData w
  writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w
  lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost
  hSeq : Transactions13 (initTx :: rest) before after
  hClean : PreInitClean pool masterBytes before
  initRoot : Execution21
  initTail : List Execution21
  hInitCommitted : initTx.1.committed = true
  hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1
  hInitInsts : initTx.1.instructions = initRoot :: initTail
  hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after
  initEnv : InvocationSyscalls7
  initIx : solana_instruction.Instruction
  initInfos : Slice solana_account_info.AccountInfo
  initSg : List solana_pubkey.Pubkey
  initB : PhysicalAccountState
  initA : PhysicalAccountState
  initOk : Bool
  initBody : Execution21
  hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody
  hInitProg : initIx.program_id = pool
  hInitSucc : initRoot.RootSuccess
  hInitProc : (processAt7V sp.host) initEnv pool initInfos initIx.data.slice = .ok (.Ok ())
  hInitFaith : RuntimeFaithfulPool33S (sp := sp) initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot
  hInitBounds : ∀ log, processTraceAt7S (sp := sp) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    WriteLogInBounds32 u s v w lamportPost initRoot.pre log
  hInitZ32 : ∀ log, processTraceAt7S (sp := sp) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    ZeroAssignCpiLog32 pool u s v w lamportPost initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool u s v w lamportPost env r')
      pool cellBytes cellLamports u s v w lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool u s v w lamportPost env r')
      pool system cellBytes cellLamports u s v w lamportPost t

-- source proofs/end-to-end/E2EF16BoundCorollary.lean:277-297 (AspisE2E.F16BoundCorollary.rootClass_pool_call_entry)
private theorem rootClass_pool_call_entrySZ
    {pool : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hClass : RootClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool u s v w lamportPost env r')
      pool cellBytes cellLamports u s v w lamportPost (.call ix infos sg b a ok body))
    (hProg : ix.program_id = pool) :
    EntryOwner8 infos (Execution21.call ix infos sg b a ok body).pre ∧
    AspisContracts.EntryData cellBytes infos (Execution21.call ix infos sg b a ok body) := by
  cases hClass with
  | nonPoolRoot _ _ _ _ _ _ _ hNe =>
    exact False.elim (hNe hProg)
  | poolRoot _ _ _ hEp _ =>
    cases hEp with
    | mk ix' infos' sg' b' a' ok' body' hEq _ _ _ _ hEO hED _ =>
      cases hEq
      exact ⟨hEO, hED⟩

-- source proofs/end-to-end/E2EF16BoundCorollary.lean:299-511 (AspisE2E.F16BoundCorollary.thread21_leaf_provenance_invariant_bound)
/-- Strengthened root-sequence induction (`Thread21`), identical to M-F1-6's
`thread21_leaf_provenance_invariant` except that it preserves:
1. `LeafEventFromRootBound` (all 5 root-call binding equalities),
2. `∀ i leaf, leaf ∈ sn.laneLeaves i → CanonicalWords11 leaf` (from `hInvR.eventsCanonical`), and
3. direct terminal lookup for any `.call ix infos ...` with `ix.program_id = pool` and
   `load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)` (discharging
   `EntryOwner8`/`EntryData` from `RootClassF16P`). -/
def insertionHeader (xs : List U8) : Bool :=
  decide (xs = [65#u8, 83#u8, 56#u8, 68#u8] ∨ xs = [65#u8, 83#u8, 81#u8, 56#u8])

def inserts (pool master : solana_pubkey.Pubkey) (r : Execution21) : Bool :=
  HarvestCache.owned pool master r && match r with
    | .call ix _ _ _ _ _ _ => insertionHeader (ix.data.slice.val.take 4)
    | _ => false

private theorem owned_at_zero {infos : Slice solana_account_info.AccountInfo}
    {master : solana_pubkey.Pubkey} {a0}
    (idx : Slice.index_usize infos 0#usize = .ok a0) :
    (∃ a, Slice.index_usize infos 0#usize = .ok a ∧ a.key = master) ↔ a0.key = master := by
  refine ⟨?_, fun h => ⟨_, idx, h⟩⟩
  rintro ⟨a, ha, hk⟩
  cases Result.ok_injective (ha.symm.trans idx)
  exact hk

abbrev InOrder (sp : TerminalSpec) (pool master : solana_pubkey.Pubkey)
    (mb : Array U8 32#usize) :=
  HarvestOrder.Ordered (LeafEventFromRootBoundS sp pool master mb) (inserts pool master)

theorem thread21_leaf_provenance_invariant_boundSZ_walk
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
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
    (verifierBoundary : VRBoundary sp.vr invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (_systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (rs : List Execution21) (entry after : PhysicalAccountState)
    (hThread : Thread21 rs entry after)
    (hRoots : ∀ r ∈ rs,
      RootClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool u s v w lamportPost env r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (laneLeaves0 : Fin 8 → List Digest12)
    (events0 : List InsertedLeafEvent)
    (snapshots0 : List (RecordedForestSnapshot pool master))
    (hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 entry) :
    ∃ (laneLeavesEnd : Fin 8 → List Digest12)
      (addedEvs : List (Nat × InsertedLeafEvent))
      (addedSnaps : List (Nat × RecordedForestSnapshot pool master)),
      InOrder sp pool master masterBytes rs (addedEvs.map Prod.snd) ∧
      addedEvs.length ≤ (rs.filter (HarvestCache.owned pool master)).length ∧
      AspisE2E.HarvestCache.Walk rs.length laneLeaves0 laneLeavesEnd
        (addedEvs.map Prod.snd) (addedSnaps.map Prod.snd) ∧
      (∀ p ∈ addedEvs, ∃ hlt : p.1 < rs.length,
        LeafEventFromRootBoundS (sp := sp) pool master masterBytes (rs[p.1]'hlt) p.2) ∧
      (∀ q ∈ addedSnaps, ∃ _hlt : q.1 < rs.length,
        (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i → CanonicalWords11 leaf) ∧
        (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i →
          (∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf) ∨
          (∃ p ∈ addedEvs, p.1 < q.1 ∧ p.2.lane = i ∧ p.2.pairLeaf = leaf))) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeavesEnd
        (addedEvs.map Prod.snd ++ events0) (addedSnaps.map Prod.snd ++ snapshots0) after ∧
      (∀ (j : Nat) (hj : j < rs.length)
        (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
        (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
        (inputs : pair_forest.TerminalInputsV1),
        rs[j]'hj = .call ix infos sg b a ok body →
        ix.program_id = pool →
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        (∃ snap ∈ snapshots0,
          snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.checkpointSeq = terminalAnchorSeq inputs.request) ∨
        (∃ q ∈ addedSnaps, q.1 < j ∧
          q.2.globalRoot = terminalAnchorRoot inputs.request ∧
          q.2.checkpointSeq = terminalAnchorSeq inputs.request)) := by
  induction hThread generalizing laneLeaves0 events0 snapshots0 with
  | nil st =>
    refine ⟨laneLeaves0, [], [], List.Forall₂.nil, Nat.le_refl _, .nil _, (fun _ h => nomatch h), (fun _ h => nomatch h), hInv0, ?_⟩
    intro j hj; simp at hj
  | cons r rest b a link hTail ih =>
    have hInvR : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 r.pre := by
      rw [link]; exact hInv0
    have hClassR := hRoots r List.mem_cons_self
    have hStepR : ∃ (lMid : Fin 8 → List Digest12) (evR : List InsertedLeafEvent)
        (snR : List (RecordedForestSnapshot pool master)),
        (inserts pool master r = true ↔ evR.length = 1) ∧
        LaneHistoryStep laneLeaves0 lMid evR ∧
        (∀ sn ∈ snR, sn.laneLeaves = laneLeaves0) ∧
        (∀ ev ∈ evR, LeafEventFromRootBoundS (sp := sp) pool master masterBytes r ev) ∧
        (∀ sn ∈ snR,
          (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ sn.laneLeaves i → CanonicalWords11 leaf) ∧
          (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ sn.laneLeaves i →
            ∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf)) ∧
        PoolTreeStateInv pool master masterBytes laneKeys lMid (evR ++ events0) (snR ++ snapshots0) r.post := by
      cases hClassR with
      | nonPoolRoot ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate =>
        exact ⟨laneLeaves0, [], [], by simp [inserts, HarvestCache.owned, hNe], .unchanged, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
          by simpa only [Execution21.post, List.nil_append, hAll.1, ↓reduceIte] using
            nonPool_preserves_tree_inv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0
              ix infos sg b' a' ok body hNe hAll hEp hAtom hZero (AspisE2E.PortH.nestedPoolGateS_orig pool _ hGate) hInvR⟩
      | poolRoot env _ hSucc hEp hAppR =>
        have hSrc := (poolRootSourceF16_of_entrypointSZ (sp := sp)) env pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellBytes cellLamports lamportsCarried r hEp hAppR.2
        cases hSrc with
        | «initialize» ix infos _ _ _ _ _ hEq hProg rent _ r0 r1 log hT hF hB hZ hOk hEO hED header =>
          exact ⟨laneLeaves0, [], [], by rw [hEq]; simp [inserts, header, insertionHeader] <;> decide, .unchanged, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
            initialize_later_preserves_tree_inv_row pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hZ hOk hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR⟩
        | deposit ix infos sg b' a' ok body hEq hProg rent _ r0 r1 log hT hF hB hZ hOk hEO hED header =>
          obtain ⟨lMid, evR, hEvSpec, ⟨auxAccount, auxIdx, auxLength⟩, laneStep, hInvPost⟩ :=
            deposit_preserves_tree_inv_row_lane pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hZ hOk hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          have selected : inserts pool master r = true ↔ evR.length = 1 := by
            rw [hEq]
            simp only [inserts, HarvestCache.owned, Bool.and_eq_true, decide_eq_true_eq, hProg,
              true_and, owned_at_zero auxIdx, header, auxLength]
            simp [insertionHeader]
          refine ⟨lMid, evR, [], selected, laneStep, (fun _ h => nomatch h), ?_, (fun _ h => nomatch h), hInvPost⟩
          intro ev hev
          obtain ⟨inputs, drv, a0, comm, leaf, lid, hLt, hC, hDL, hPair, hLd, hDrv, hA0, hA0M, rfl⟩ := hEvSpec ev hev
          exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
            rent, r0, r1, log, inputs, drv, a0, hT, hLd, hDrv, hA0, hA0M, rfl, rfl, rfl, rfl, hC, hDL, hPair⟩
        | checkpoint ix infos _ _ _ _ _ hEq hProg rent _ r0 r1 log hT hF hB hZ hOk hEO hED header =>
          obtain ⟨snR, hSnLeaves, hInvPost⟩ :=
            checkpoint_preserves_tree_inv_row pool system master masterBytes hMasterBytes
              eqRow bytesRow boxFromVec cellBytes carried builders hPoolNeSys u s v w
              ownerRow writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hZ hOk hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨laneLeaves0, [], snR, by rw [hEq]; simp [inserts, header, insertionHeader] <;> decide, .unchanged, hSnLeaves, (fun _ h => nomatch h), ?_, hInvPost⟩
          intro sn hsn
          refine ⟨?_, ?_⟩
          · intro i leaf hMem
            rw [hSnLeaves sn hsn] at hMem
            obtain ⟨ev, hev, _, hPair⟩ := hInvR.leavesFromEvents i leaf hMem
            rw [← hPair]
            exact hInvR.eventsCanonical ev hev
          · intro i leaf hMem
            rw [hSnLeaves sn hsn] at hMem
            exact hInvR.leavesFromEvents i leaf hMem
        | terminal ix infos sg b' a' ok body hEq hProg clock rent hClock hRent r0 r1 log hT hF hB hZ hOk hEO hED header =>
          obtain ⟨_, lMid, evR, hEvSpec, ⟨auxAccount, auxIdx, auxLength⟩, laneStep, hInvPost⟩ :=
            (AspisE2E.PortH.M2.TT.terminal_preserves_tree_invS_row_lane (sp := sp)) pool token system master masterBytes hMasterBytes
              eqRow bytesRow clone metas invoke verifierBoundary cellBytes carried builders
              tokenId hPoolNeSys hPoolNeTok u s v w ownerRow verifierFrame writeData writeFrame
              r hSucc env ix infos sg b' a' ok body hEq hProg infos ix.data.slice clock clock.slot rent
              hClock hRent rfl rfl rfl r0 r1 log hT hF hB hZ hOk hEO hED hAppR.1
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          have selected : inserts pool master r = true ↔ evR.length = 1 := by
            rw [hEq]
            simp only [inserts, HarvestCache.owned, Bool.and_eq_true, decide_eq_true_eq, hProg,
              true_and, owned_at_zero auxIdx, header, auxLength]
            simp [insertionHeader]
          refine ⟨lMid, evR, [], selected, laneStep, (fun _ h => nomatch h), ?_, (fun _ h => nomatch h), hInvPost⟩
          intro ev hev
          obtain ⟨inputs, hLt, hLd, hPB, hCase⟩ := hEvSpec ev hev
          rcases hCase with ⟨pub, hPub, rfl⟩ | ⟨pub, hPub, rfl⟩
          · exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
              clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
          · exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
              clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
    obtain ⟨lMid, evR, snR, selected, laneStep, snStep, hEvR, hSnR, hInvMid⟩ := hStepR
    obtain ⟨lEnd, evTail, snTail, orderedTail, boundTail, walkTail, hEvTail, hSnTail, hInvEnd, hTermTail⟩ :=
      ih (fun x hx => hRoots x (List.mem_cons_of_mem r hx)) lMid (evR ++ events0) (snR ++ snapshots0) hInvMid
    let addedEvs : List (Nat × InsertedLeafEvent) :=
      evTail.map (fun p => (p.1 + 1, p.2)) ++ evR.map (fun ev => (0, ev))
    let addedSnaps : List (Nat × RecordedForestSnapshot pool master) :=
      snTail.map (fun q => (q.1 + 1, q.2)) ++ snR.map (fun sn => (0, sn))
    refine ⟨lEnd, addedEvs, addedSnaps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have small : evR.length ≤ 1 := by cases laneStep <;> simp
      have first := HarvestOrder.single small selected hEvR
      simpa [addedEvs, List.map_map, Function.comp_def] using HarvestOrder.append first orderedTail
    · simp only [addedEvs, List.length_append, List.length_map]
      cases laneStep with
      | unchanged =>
        simp only [List.length_nil, Nat.add_zero, List.filter_cons]
        split
        · rw [List.length_cons]
          omega
        · exact boundTail
      | append ev =>
        have hr := HarvestCache.inserted_owned bytesRow hMasterBytes (hEvR ev List.mem_cons_self)
        simp only [List.filter_cons, hr, ite_true, List.length_cons, List.length_nil]
        omega
    · have path := AspisE2E.HarvestCache.Walk.cons laneStep
        (AspisE2E.HarvestCache.capacity hInvMid) snStep walkTail
      have he : addedEvs.map Prod.snd = evTail.map Prod.snd ++ evR := by
        simp [addedEvs, List.map_map, Function.comp_def]
      have hs : addedSnaps.map Prod.snd = snTail.map Prod.snd ++ snR := by
        simp [addedSnaps, List.map_map, Function.comp_def]
      rw [he, hs]
      exact path
    · intro p hp
      simp only [addedEvs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨ev, hev, rfl⟩
      · obtain ⟨hlt, hFr⟩ := hEvTail q hq
        exact ⟨Nat.succ_lt_succ hlt, by simpa using hFr⟩
      · exact ⟨Nat.zero_lt_succ _, by simpa using hEvR ev hev⟩
    · intro q hq
      simp only [addedSnaps, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨sn, hsn, rfl⟩
      · obtain ⟨hlt, hCan, hL⟩ := hSnTail q' hq'
        refine ⟨Nat.succ_lt_succ hlt, hCan, fun i leaf hMem => ?_⟩
        rcases hL i leaf hMem with ⟨ev, hev, h1, h2⟩ | ⟨p, hp, hpLt, h1, h2⟩
        · rcases List.mem_append.mp hev with hInR | hOld
          · exact Or.inr ⟨(0, ev), List.mem_append_right _ (List.mem_map.mpr ⟨ev, hInR, rfl⟩),
              Nat.zero_lt_succ _, h1, h2⟩
          · exact Or.inl ⟨ev, hOld, h1, h2⟩
        · exact Or.inr ⟨(p.1 + 1, p.2), List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩),
            Nat.succ_lt_succ hpLt, h1, h2⟩
      · exact ⟨Nat.zero_lt_succ _, (hSnR sn hsn).1, fun i leaf hMem => Or.inl ((hSnR sn hsn).2 i leaf hMem)⟩
    · have hEvMap : addedEvs.map Prod.snd ++ events0 = evTail.map Prod.snd ++ (evR ++ events0) := by
        simp [addedEvs, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      have hSnMap : addedSnaps.map Prod.snd ++ snapshots0 = snTail.map Prod.snd ++ (snR ++ snapshots0) := by
        simp [addedSnaps, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rw [hEvMap, hSnMap]; exact hInvEnd
    · intro j hj ix infos sg b' a' ok body inputs hREq hProg hLoad hTarget
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hREq
        subst hREq
        obtain ⟨hEO, hED⟩ := (rootClass_pool_call_entrySZ (sp := sp)) hClassR hProg
        obtain ⟨_, ca, _, _, _, hCkDec, hRootEq, hSeqEq⟩ :=
          terminal_load_anchor_extract eqRow cellBytes carried (.call ix infos sg b' a' ok body)
            pool infos ix.data.slice hEO hED inputs hLoad
        rw [hTarget] at hCkDec
        obtain ⟨sn, hSn, hR, hS⟩ := hInvR.checkpointsBacked ca.key inputs.checkpoint hCkDec
        exact Or.inl ⟨sn, hSn, hR.symm.trans hRootEq, hS.symm.trans hSeqEq⟩
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_succ] at hREq
        rcases hTermTail j' hj' ix infos sg b' a' ok body inputs hREq hProg hLoad hTarget with
          ⟨sn, hSn, hR, hS⟩ | ⟨q, hq, hqLt, hR, hS⟩
        · rcases List.mem_append.mp hSn with hInR | hOld
          · exact Or.inr ⟨(0, sn), List.mem_append_right _ (List.mem_map.mpr ⟨sn, hInR, rfl⟩),
              Nat.zero_lt_succ j', hR, hS⟩
          · exact Or.inl ⟨sn, hOld, hR, hS⟩
        · exact Or.inr ⟨(q.1 + 1, q.2), List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩),
            Nat.succ_lt_succ hqLt, hR, hS⟩

theorem thread21_leaf_provenance_invariant_boundSZ
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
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
    (verifierBoundary : VRBoundary sp.vr invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (builders : SystemBuilders12)
    (_systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (laneKeys : Fin 8 → solana_pubkey.Pubkey)
    (rs : List Execution21) (entry after : PhysicalAccountState)
    (hThread : Thread21 rs entry after)
    (hRoots : ∀ r ∈ rs,
      RootClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool u s v w lamportPost env r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (laneLeaves0 : Fin 8 → List Digest12)
    (events0 : List InsertedLeafEvent)
    (snapshots0 : List (RecordedForestSnapshot pool master))
    (hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 entry) :
    ∃ (laneLeavesEnd : Fin 8 → List Digest12)
      (addedEvs : List (Nat × InsertedLeafEvent))
      (addedSnaps : List (Nat × RecordedForestSnapshot pool master)),
      (∀ p ∈ addedEvs, ∃ hlt : p.1 < rs.length,
        LeafEventFromRootBoundS (sp := sp) pool master masterBytes (rs[p.1]'hlt) p.2) ∧
      (∀ q ∈ addedSnaps, ∃ _hlt : q.1 < rs.length,
        (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i → CanonicalWords11 leaf) ∧
        (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ q.2.laneLeaves i →
          (∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf) ∨
          (∃ p ∈ addedEvs, p.1 < q.1 ∧ p.2.lane = i ∧ p.2.pairLeaf = leaf))) ∧
      PoolTreeStateInv pool master masterBytes laneKeys laneLeavesEnd
        (addedEvs.map Prod.snd ++ events0) (addedSnaps.map Prod.snd ++ snapshots0) after ∧
      (∀ (j : Nat) (hj : j < rs.length)
        (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
        (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
        (inputs : pair_forest.TerminalInputsV1),
        rs[j]'hj = .call ix infos sg b a ok body →
        ix.program_id = pool →
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        (∃ snap ∈ snapshots0,
          snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.checkpointSeq = terminalAnchorSeq inputs.request) ∨
        (∃ q ∈ addedSnaps, q.1 < j ∧
          q.2.globalRoot = terminalAnchorRoot inputs.request ∧
          q.2.checkpointSeq = terminalAnchorSeq inputs.request)) := by

  obtain ⟨ls, es, ss, _, _, _, he, hs, hi, ht⟩ :=
    thread21_leaf_provenance_invariant_boundSZ_walk pool token system master masterBytes hMasterBytes eqRow bytesRow boxFromVec clone metas createExecute createBoundary createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary cellBytes carried cellLamports lamportsCarried builders _systemId tokenId hPoolNeSys hPoolNeTok u s v w lamportPost ownerRow unsignedFrame signedFrame createFrame verifierFrame writeData writeFrame lamportBoundary laneKeys rs entry after hThread hRoots laneLeaves0 events0 snapshots0 hInv0
  exact ⟨ls, es, ss, he, hs, hi, ht⟩

#print axioms thread21_leaf_provenance_invariant_boundSZ_walk
#print axioms thread21_leaf_provenance_invariant_boundSZ

/-- Committed instruction roots after initialization, including non-Pool roots.
Rolled-back transactions make no changes to this replay, though their
physical execution still needs a separate query account. -/
def committedCount (ts : List ObservedTransaction13) : Nat :=
  (ts.map fun t => if t.1.committed then t.1.instructions.length else 0).sum

-- source proofs/end-to-end/E2EF16BoundCorollary.lean:515-820 (AspisE2E.F16BoundCorollary.checkpoint_tree_sequence_invariant_bound)
/-- **Strengthened M-F1-6 Corollary (`checkpoint_tree_sequence_invariant_bound`)**:
Proved directly from M-F1-6's exact premises (`F16SequenceHyps`, ZERO extra hypotheses),
constructing the concrete checkpoint snapshot table `ckAt` from the sequence's recorded
`LeafProvenanceSnapshotBound` list and exporting:
- all 5 root-call binding equalities (`LeafEventFromRootBound`),
- snapshot leaf canonicality (`hLeavesCanon`), and
- automatic terminal-root anchor lookup for every committed Pool `.call` root decoding as a
  terminal targeting `masterBytes` (eliminating `LeafEventFromRootBound` and `TerminalRootExecutes`
  as unproved bridges in `E2EPoolLedgerRefinement`). -/
theorem checkpoint_tree_sequence_invariant_boundSZ_lane_history
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    (∀ t ∈ rest, ¬ PreInitClean pool masterBytes t.1.before ∧
      ∃ key, slotOne initTx = some key ∧ laneSeen pool masterBytes t.1.before key = true) ∧
    ∃ (ckAt : Nat → Nat → List (Fin 8 → List Digest12)),
      (∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
        InOrder sp pool master masterBytes (HarvestCache.committedRoots (initTx :: rest))
          (evs.map LeafEventProvenanceBoundS.ev) ∧
        HarvestCache.TableCovered ((h.initTail.filter (HarvestCache.owned pool master)).length + HarvestCache.billed pool master rest)
          (evs.map LeafEventProvenanceBoundS.ev) ckAt) ∧
      ∀ (i : Nat) (hi : i < (initTx :: rest).length),
        ((initTx :: rest)[i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ((initTx :: rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by
  have hPoolNeSys0 : pool ≠ system := h.hPoolNeSys system h.systemId
  obtain ⟨initRent, initLog, hInitRent, hInitTrace, hInitFaithful, hInitBounds30, hInitZ30, hInitOk30⟩ :=
    (initialize_of_entrypoint_magicSZ (sp := sp)) h.initEnv pool h.u h.s h.v h.w h.lamportPost h.initRoot h.initIx h.initInfos
      h.hInitProc h.hInitFaith h.hInitBounds h.hInitZ32 h.hInitMagic
  have hSeq := h.hSeq
  simp only [Transactions13] at hSeq
  obtain ⟨hInitBefore, hRestSeq⟩ := hSeq
  have hInitThread := h.hInitThread
  rw [h.hInitInsts] at hInitThread
  cases hInitThread with
  | cons _ _ _ _ hInitLink hInitTailThread =>
    have hCleanEntry : PreInitClean pool masterBytes initTx.1.entry :=
      preprocess_preserves_preInitClean pool system masterBytes hPoolNeSys0 initTx.1 h.hInitPreprocess
        (hInitBefore ▸ h.hClean)
    have hCleanRoot : PreInitClean pool masterBytes h.initRoot.pre := hInitLink ▸ hCleanEntry
    obtain ⟨laneKeys, laneSlots, hInvAfterInitRoot⟩ :=
      initialize_establishes_tree_inv_row pool token system master masterBytes h.hMasterBytes h.eqRow h.builders h.tokenId
        h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.ownerRow h.writeData h.writeFrame h.initRoot h.hInitSucc
        h.initInfos h.initIx.data.slice initRent () () initLog hInitTrace hInitFaithful hInitBounds30 hInitZ30 hInitOk30
        (h.hInitCopy initRent initLog hInitRent hInitTrace) h.hInitMasterKey hCleanRoot
    obtain ⟨lInitEnd, evInitTail, snInitTail, initOrdered, initBound, initWalk, hEvInitTail, hSnInitTail, hInvInitAfter, hTermInitTail⟩ :=
      (thread21_leaf_provenance_invariant_boundSZ_walk (sp := sp)) pool token system master masterBytes h.hMasterBytes
        h.eqRow h.bytesRow h.boxFromVec h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        cellBytes h.carried cellLamports h.lamportsCarried h.builders
        h.systemId h.tokenId h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.lamportPost h.ownerRow
        h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame h.writeData h.writeFrame h.lamportBoundary
        laneKeys h.initTail h.initRoot.post initTx.1.after hInitTailThread h.hInitTailRoots
        (fun _ => []) [] [] hInvAfterInitRoot
    let evProvs0 : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes [initTx]) :=
      evInitTail.attach.map (fun ⟨p, hp⟩ =>
        let hlt := (hEvInitTail p hp).1
        { txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [h.hInitCommitted]
          rootLt := by simp [h.hInitInsts, hlt]
          ev := p.2
          hFromRoot := by simpa [h.hInitInsts] using (hEvInitTail p hp).2 })
    let snProvs0 : List (LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes [initTx]) :=
      snInitTail.attach.map (fun ⟨q, hq⟩ =>
        let hqSpec := hSnInitTail q hq
        { txIdx := 0, rootIdx := q.1 + 1, txLt := by simp, txCommitted := by simp [h.hInitCommitted]
          rootLt := by simp [h.hInitInsts, hqSpec.1]
          snap := q.2
          hLeavesCanon := hqSpec.2.1
          hLeavesProvenance := fun lane leaf hMem => by
            rcases hqSpec.2.2 lane leaf hMem with ⟨_, hNil, _⟩ | ⟨p, hp, hpLt, h1, h2⟩
            · exact False.elim (List.not_mem_nil hNil)
            · exact ⟨{ txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [h.hInitCommitted]
                       rootLt := by simp [h.hInitInsts, (hEvInitTail p hp).1]
                       ev := p.2
                       hFromRoot := by simpa [h.hInitInsts] using (hEvInitTail p hp).2 },
                Or.inr ⟨rfl, Nat.succ_lt_succ hpLt⟩, h1, h2⟩ })
    have hEvMap0 : evProvs0.map LeafEventProvenanceBoundS.ev = evInitTail.map Prod.snd := by
      simp only [evProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this evInitTail
    have hSnMap0 : snProvs0.map LeafProvenanceSnapshotBoundS.snap = snInitTail.map Prod.snd := by
      simp only [snProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this snInitTail
    have hInvBase : PoolTreeStateInv pool master masterBytes laneKeys lInitEnd
        (evProvs0.map LeafEventProvenanceBoundS.ev) (snProvs0.map LeafProvenanceSnapshotBoundS.snap) initTx.1.after := by
      rw [hEvMap0, hSnMap0]
      simpa only [List.append_nil] using hInvInitAfter
    have hBaseTerm : ∀ (i : Nat) (hi : i < ([initTx] : List ObservedTransaction13).length),
        ([initTx][i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ([initTx][i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ([initTx][i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ snap ∈ snProvs0,
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by
      intro i hi _ j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero] at hj hREq
      cases j with
      | zero =>
        -- `initRoot` has magic `AS8I`, contradicting `load_terminal_inputs_magic` (`ASQ8`)!
        have hEq0 : h.initRoot = .call ix infos sg b a ok body := by
          simpa [h.hInitInsts] using hREq
        have hIxEq : ix = h.initIx := by
          have := h.hInitEq.symm.trans hEq0
          cases this; rfl
        have hMagT := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad
        rw [hIxEq, h.hInitMagic] at hMagT
        have hByte2 := congrArg (fun l => l[2]?) hMagT
        simp at hByte2
      | succ j' =>
        have hj' : j' < h.initTail.length := by simp [h.hInitInsts] at hj; omega
        have hREq' : h.initTail[j']'hj' = .call ix infos sg b a ok body := by
          simpa [h.hInitInsts] using hREq
        rcases hTermInitTail j' hj' ix infos sg b a ok body inputs hREq' hProg hLoad hTgt with
          ⟨_, hNil, _⟩ | ⟨q, hq, hqLt, hR, hS⟩
        · exact False.elim (List.not_mem_nil hNil)
        · refine ⟨_, List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩,
            Or.inr ⟨rfl, Nat.succ_lt_succ hqLt⟩, hR, hS⟩
    -- Induct over `rest` from the back (`List.reverseRecOn`) keeping `snap ∈ snProvs`!
    have hInd : ∀ (rs' : List ObservedTransaction13) (endSt : PhysicalAccountState),
        Transactions13 rs' initTx.1.after endSt →
        (∀ t ∈ rs', TxClassF16PS (sp := sp) (fun env r' => TerminalRootAppendSoundS (sp := sp) env pool masterBytes r' ∧
        ZRowS (sp := sp) pool h.u h.s h.v h.w h.lamportPost env r')
          pool system cellBytes cellLamports h.u h.s h.v h.w h.lamportPost t) →
        ∃ (lCur : Fin 8 → List Digest12)
          (evProvs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rs')))
          (snProvs : List (LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rs'))),
          InOrder sp pool master masterBytes (h.initTail ++ HarvestCache.committedRoots rs')
            (evProvs.map LeafEventProvenanceBoundS.ev) ∧
          evProvs.length ≤ (h.initTail.filter (HarvestCache.owned pool master)).length +
            HarvestCache.billed pool master rs' ∧
          HarvestCache.Walk (h.initTail.length + committedCount rs') (fun _ => []) lCur
            (evProvs.map LeafEventProvenanceBoundS.ev) (snProvs.map LeafProvenanceSnapshotBoundS.snap) ∧
          PoolTreeStateInv pool master masterBytes laneKeys lCur
            (evProvs.map LeafEventProvenanceBoundS.ev) (snProvs.map LeafProvenanceSnapshotBoundS.snap) endSt ∧
          (∀ (i : Nat) (hi : i < (initTx :: rs').length),
            ((initTx :: rs')[i]'hi).1.committed = true →
            ∀ (j : Nat) (hj : j < ((initTx :: rs')[i]'hi).1.instructions.length)
              (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
              (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
              (inputs : pair_forest.TerminalInputsV1),
              ((initTx :: rs')[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
              ix.program_id = pool →
              pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
              terminalPoolBytes inputs.request = masterBytes →
              ∃ snap ∈ snProvs,
                (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
                snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
                snap.snap.checkpointSeq = terminalAnchorSeq inputs.request) := by
      intro rs' endSt hRS hRC
      induction rs' using List.reverseRecOn generalizing endSt with
      | nil =>
        have hEq : initTx.1.after = endSt := hRS
        subst hEq
        refine ⟨lInitEnd, evProvs0, snProvs0, ?_, ?_, ?_, hInvBase, hBaseTerm⟩
        · rw [hEvMap0]
          simpa [HarvestCache.committedRoots] using initOrdered
        · simpa [evProvs0, HarvestCache.billed, HarvestCache.committedRoots] using initBound
        rw [hEvMap0, hSnMap0]
        exact initWalk
      | append_singleton pref tx ih =>
        have hSplit : ∃ mid, Transactions13 pref initTx.1.after mid ∧ tx.1.before = mid ∧ tx.1.after = endSt := by
          clear ih hRC
          have : ∀ (l : List ObservedTransaction13) (b0 : PhysicalAccountState),
              Transactions13 (l ++ [tx]) b0 endSt →
              ∃ mid, Transactions13 l b0 mid ∧ tx.1.before = mid ∧ tx.1.after = endSt := by
            intro l; induction l with
            | nil => intro b0 h'; simp only [List.nil_append, Transactions13] at h' ⊢; exact ⟨b0, rfl, h'.1, h'.2⟩
            | cons x xs ihL =>
              intro b0 h'; simp only [List.cons_append, Transactions13] at h' ⊢
              obtain ⟨mid, h1, h2, h3⟩ := ihL x.1.after h'.2
              exact ⟨mid, ⟨h'.1, h1⟩, h2, h3⟩
          exact this pref initTx.1.after hRS
        obtain ⟨mid, hPrefSeq, hTxBefore, hTxAfter⟩ := hSplit
        obtain ⟨lMid, evPref, snPref, prefOrdered, prefBound, prefWalk, hInvMid, hPrefTerm⟩ := ih mid hPrefSeq
          (fun t ht => hRC t (List.mem_append_left _ ht))
        have hTxClass := hRC tx (List.mem_append_right _ List.mem_cons_self)
        cases hTxClass with
        | failed hFailed hRow =>
          have hOutEq : tx.1.after = tx.1.rolledBack := by simp [Transaction21.after, hFailed]
          have hInvEnd : PoolTreeStateInv pool master masterBytes laneKeys lMid
              (evPref.map LeafEventProvenanceBoundS.ev) (snPref.map LeafProvenanceSnapshotBoundS.snap) endSt := by
            rw [← hTxAfter, hOutEq]
            exact failed_preserves_tree_inv pool system master masterBytes hPoolNeSys0 laneKeys lMid _ _
              tx.1 hRow (hTxBefore ▸ hInvMid)
          refine ⟨lMid, evPref.map LeafEventProvenanceBoundS.weakenPrefix,
            snPref.map LeafProvenanceSnapshotBoundS.weakenPrefix, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [HarvestCache.committedRoots, hFailed, List.map_map, Function.comp_def,
              LeafEventProvenanceBoundS.weakenPrefix] using prefOrdered
          · simpa [HarvestCache.billed, HarvestCache.committedRoots, hFailed] using prefBound
          · simpa [committedCount, hFailed, List.map_map, Function.comp_def,
              LeafEventProvenanceBoundS.weakenPrefix, LeafProvenanceSnapshotBoundS.weakenPrefix] using prefWalk
          · simpa [List.map_map, Function.comp_def, LeafEventProvenanceBoundS.weakenPrefix,
              LeafProvenanceSnapshotBoundS.weakenPrefix] using hInvEnd
          · intro i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
            have hi' : i < ((initTx :: pref) ++ [tx]).length := hi
            change ((initTx :: pref) ++ [tx])[i].1.committed = true at hComm
            change j < ((initTx :: pref) ++ [tx])[i].1.instructions.length at hj
            change ((initTx :: pref) ++ [tx])[i].1.instructions[j] = .call ix infos sg b a ok body at hREq
            by_cases hLt : i < (initTx :: pref).length
            · simp only [List.getElem_append_left hLt] at hComm hj hREq
              obtain ⟨sn, hSnMem, hOrd, hR, hS⟩ :=
                hPrefTerm i hLt hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
              exact ⟨sn.weakenPrefix, List.mem_map.mpr ⟨sn, hSnMem, rfl⟩, hOrd, hR, hS⟩
            · have hEqI : i = (initTx :: pref).length := by
                simp only [List.length_append, List.length_singleton] at hi'; omega
              subst hEqI
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hComm
              exact False.elim (Bool.noConfusion (hFailed.symm.trans hComm))
        | committed hCommitted hPreprocess hThread hRoots =>
          have hInvEntry := preprocess_preserves_tree_inv pool system master masterBytes hPoolNeSys0
            laneKeys lMid _ _ tx.1 hPreprocess (hTxBefore ▸ hInvMid)
          obtain ⟨lAfter, addedEvs, addedSnaps, txOrdered, txBound, txWalk, hAddedEvs, hAddedSnaps, hInvAfter, hTxTerm⟩ :=
            (thread21_leaf_provenance_invariant_boundSZ_walk (sp := sp)) pool token system master masterBytes h.hMasterBytes
              h.eqRow h.bytesRow h.boxFromVec h.clone h.metas h.createExecute h.createBoundary
              h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
              cellBytes h.carried cellLamports h.lamportsCarried h.builders
              h.systemId h.tokenId h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.lamportPost h.ownerRow
              h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame h.writeData h.writeFrame h.lamportBoundary
              laneKeys tx.1.instructions tx.1.entry tx.1.after hThread
              hRoots lMid
              (evPref.map LeafEventProvenanceBoundS.ev) (snPref.map LeafProvenanceSnapshotBoundS.snap) hInvEntry
          let txIdxNow := (initTx :: pref).length
          let newEvProvs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes ((initTx :: pref) ++ [tx])) :=
            addedEvs.attach.map (fun ⟨p, hp⟩ =>
              let hlt := (hAddedEvs p hp).1
              { txIdx := txIdxNow, rootIdx := p.1
                txLt := by simp [txIdxNow]
                txCommitted := by simp [txIdxNow, hCommitted]
                rootLt := by simpa [txIdxNow] using hlt
                ev := p.2
                hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 })
          let newSnProvs : List (LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes ((initTx :: pref) ++ [tx])) :=
            addedSnaps.attach.map (fun ⟨q, hq⟩ =>
              let hqSpec := hAddedSnaps q hq
              { txIdx := txIdxNow, rootIdx := q.1
                txLt := by simp [txIdxNow]
                txCommitted := by simp [txIdxNow, hCommitted]
                rootLt := by simpa [txIdxNow] using hqSpec.1
                snap := q.2
                hLeavesCanon := hqSpec.2.1
                hLeavesProvenance := fun lane leaf hMem => by
                  rcases hqSpec.2.2 lane leaf hMem with ⟨ev, hev, h1, h2⟩ | ⟨p, hp, hpLt, h1, h2⟩
                  · obtain ⟨evP, _, rfl⟩ := List.mem_map.mp hev
                    exact ⟨evP.weakenPrefix, Or.inl evP.txLt, h1, h2⟩
                  · exact ⟨{ txIdx := txIdxNow, rootIdx := p.1
                             txLt := by simp [txIdxNow]
                             txCommitted := by simp [txIdxNow, hCommitted]
                             rootLt := by simpa [txIdxNow] using (hAddedEvs p hp).1
                             ev := p.2
                             hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 },
                      Or.inr ⟨rfl, hpLt⟩, h1, h2⟩ })
          have hEM : (newEvProvs ++ evPref.map LeafEventProvenanceBoundS.weakenPrefix).map LeafEventProvenanceBoundS.ev =
              addedEvs.map Prod.snd ++ evPref.map LeafEventProvenanceBoundS.ev := by
            simp only [List.map_append, newEvProvs, List.map_map, Function.comp_def, LeafEventProvenanceBoundS.weakenPrefix]
            congr 1
            have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
              intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
            exact this addedEvs
          have hSM : (newSnProvs ++ snPref.map LeafProvenanceSnapshotBoundS.weakenPrefix).map LeafProvenanceSnapshotBoundS.snap =
              addedSnaps.map Prod.snd ++ snPref.map LeafProvenanceSnapshotBoundS.snap := by
            simp only [List.map_append, newSnProvs, List.map_map, Function.comp_def, LeafProvenanceSnapshotBoundS.weakenPrefix]
            congr 1
            have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
              intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
            exact this addedSnaps
          refine ⟨lAfter, newEvProvs ++ evPref.map LeafEventProvenanceBoundS.weakenPrefix,
            newSnProvs ++ snPref.map LeafProvenanceSnapshotBoundS.weakenPrefix, ?_, ?_, ?_, ?_, ?_⟩
          · change InOrder sp pool master masterBytes (h.initTail ++ HarvestCache.committedRoots (pref ++ [tx]))
              ((newEvProvs ++ evPref.map LeafEventProvenanceBoundS.weakenPrefix).map LeafEventProvenanceBoundS.ev)
            rw [hEM]
            simpa [HarvestCache.committedRoots, hCommitted, List.append_assoc] using
              HarvestOrder.append prefOrdered txOrdered
          · simp [newEvProvs, HarvestCache.billed, HarvestCache.committedRoots, hCommitted] at prefBound ⊢
            omega
          · change HarvestCache.Walk (h.initTail.length + committedCount (pref ++ [tx])) (fun _ => []) lAfter
              ((newEvProvs ++ evPref.map LeafEventProvenanceBoundS.weakenPrefix).map LeafEventProvenanceBoundS.ev)
              ((newSnProvs ++ snPref.map LeafProvenanceSnapshotBoundS.weakenPrefix).map LeafProvenanceSnapshotBoundS.snap)
            rw [hEM, hSM]
            simpa [committedCount, hCommitted, Nat.add_assoc] using prefWalk.concat txWalk
          · change PoolTreeStateInv pool master masterBytes laneKeys lAfter
              ((newEvProvs ++ evPref.map LeafEventProvenanceBoundS.weakenPrefix).map LeafEventProvenanceBoundS.ev)
              ((newSnProvs ++ snPref.map LeafProvenanceSnapshotBoundS.weakenPrefix).map LeafProvenanceSnapshotBoundS.snap) endSt
            rw [hEM, hSM, ← hTxAfter]
            exact hInvAfter
          · intro i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
            have hi' : i < ((initTx :: pref) ++ [tx]).length := hi
            change ((initTx :: pref) ++ [tx])[i].1.committed = true at hComm
            change j < ((initTx :: pref) ++ [tx])[i].1.instructions.length at hj
            change ((initTx :: pref) ++ [tx])[i].1.instructions[j] = .call ix infos sg b a ok body at hREq
            by_cases hLt : i < (initTx :: pref).length
            · simp only [List.getElem_append_left hLt] at hComm hj hREq
              obtain ⟨sn, hSnMem, hOrd, hR, hS⟩ :=
                hPrefTerm i hLt hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
              exact ⟨sn.weakenPrefix, List.mem_append_right _ (List.mem_map.mpr ⟨sn, hSnMem, rfl⟩), hOrd, hR, hS⟩
            · have hEqI : i = txIdxNow := by
                simp only [txIdxNow, List.length_append, List.length_singleton] at hi' ⊢; omega
              subst hEqI
              simp only [txIdxNow, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hj hREq
              rcases hTxTerm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt with
                ⟨sn, hSnMem, hR, hS⟩ | ⟨q, hq, hqLt, hR, hS⟩
              · obtain ⟨snP, hSnPMem, rfl⟩ := List.mem_map.mp hSnMem
                exact ⟨snP.weakenPrefix, List.mem_append_right _ (List.mem_map.mpr ⟨snP, hSnPMem, rfl⟩),
                  Or.inl snP.txLt, hR, hS⟩
              · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_attach _ _, rfl⟩),
                  Or.inr ⟨rfl, hqLt⟩, hR, hS⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨pref, hp, seq⟩ := before_member hRestSeq ht
      obtain ⟨_, _, _, _, _, _, inv, _⟩ :=
        hInd pref t.1.before seq (fun tx hx => h.hRestClass tx (hp.subset hx))
      refine ⟨live_excludes_clean inv, laneKeys 0, ?_, ?_⟩
      · obtain ⟨acct, atSlot, eq⟩ := laneSlots 0
        change Slice.index_usize h.initInfos 1#usize = .ok acct at atSlot
        simp only [slotOne, h.hInitInsts, h.hInitEq, atSlot, answer_ok, eq]
      · obtain ⟨lane, dec, _⟩ := inv.lanesValid 0
        rw [laneSeen, h.eqRow, answer_ok, Option.getD_some, decide_eq_true dec.1, Bool.true_and]
        apply (header_exact _ _).mpr
        rw [dec.2.2.2.2.1]
        exact hasMasterLaneHeader_of_laneBytes3 _ _ _ _
    obtain ⟨_, evProvs, snProvs, fullOrdered, fullBound, fullWalk, _, hGoal⟩ := hInd rest after hRestSeq h.hRestClass
    -- Construct the concrete checkpoint table `ckAt` directly from `snProvs`!
    let ckAt : Nat → Nat → List (Fin 8 → List Digest12) :=
      fun ti ri => (snProvs.filter (fun s => decide (s.txIdx = ti ∧ s.rootIdx = ri))).map (fun s => s.snap.laneLeaves)
    have ordered : InOrder sp pool master masterBytes (HarvestCache.committedRoots (initTx :: rest))
        (evProvs.map LeafEventProvenanceBoundS.ev) := by
      have skip : inserts pool master h.initRoot = false := by
        rw [h.hInitEq]
        simp [inserts, h.hInitMagic, insertionHeader] <;> decide
      simpa [InOrder, HarvestOrder.Ordered, HarvestCache.committedRoots, h.hInitCommitted,
        h.hInitInsts, skip] using fullOrdered
    refine ⟨ckAt, ⟨evProvs, ordered, HarvestCache.cover_table fullWalk (by simpa only [List.length_map] using fullBound) ckAt ?_⟩, ?_⟩
    · intro i j xs hx
      obtain ⟨sn, hs, rfl⟩ := List.mem_map.mp hx
      exact ⟨sn.snap, List.mem_map.mpr ⟨sn, (List.mem_filter.mp hs).1, rfl⟩, rfl⟩
    intro i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
    obtain ⟨snap, hSnapMem, hOrd, hRoot, hSeqEq⟩ :=
      hGoal i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
    have hInCk : snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx := by
      unfold ckAt
      exact List.mem_map.mpr ⟨snap, List.mem_filter.mpr ⟨hSnapMem, by simp⟩, rfl⟩
    exact ⟨snap, hOrd, hInCk, hRoot, hSeqEq⟩

#print axioms checkpoint_tree_sequence_invariant_boundSZ_lane_history

theorem checkpoint_tree_sequence_invariant_boundSZ_history
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    (∀ t ∈ rest, ¬ PreInitClean pool masterBytes t.1.before) ∧
    ∃ (ckAt : Nat → Nat → List (Fin 8 → List Digest12)),
      (∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
        InOrder sp pool master masterBytes (HarvestCache.committedRoots (initTx :: rest))
          (evs.map LeafEventProvenanceBoundS.ev) ∧
        HarvestCache.TableCovered ((h.initTail.filter (HarvestCache.owned pool master)).length + HarvestCache.billed pool master rest)
          (evs.map LeafEventProvenanceBoundS.ev) ckAt) ∧
      ∀ (i : Nat) (hi : i < (initTx :: rest).length),
        ((initTx :: rest)[i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ((initTx :: rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by
  obtain ⟨live, trace⟩ := checkpoint_tree_sequence_invariant_boundSZ_lane_history h
  exact ⟨fun t ht => (live t ht).1, trace⟩

theorem checkpoint_tree_sequence_invariant_boundSZ_replay
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∃ (ckAt : Nat → Nat → List (Fin 8 → List Digest12)),
      (∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
        InOrder sp pool master masterBytes (HarvestCache.committedRoots (initTx :: rest))
          (evs.map LeafEventProvenanceBoundS.ev) ∧
        HarvestCache.TableCovered ((h.initTail.filter (HarvestCache.owned pool master)).length + HarvestCache.billed pool master rest)
          (evs.map LeafEventProvenanceBoundS.ev) ckAt) ∧
      ∀ (i : Nat) (hi : i < (initTx :: rest).length),
        ((initTx :: rest)[i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ((initTx :: rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request :=
  (checkpoint_tree_sequence_invariant_boundSZ_history h).2

theorem master_suffix_unique
    {pool token system master : solana_pubkey.Pubkey} {mb mb' : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {x y : ObservedTransaction13} {xs ys ts : List ObservedTransaction13}
    {a b c d : PhysicalAccountState}
    (h : F16SequenceHypsSZ sp pool token system master mb cellBytes cellLamports x xs a b)
    (k : F16SequenceHypsSZ sp pool token system master mb' cellBytes cellLamports y ys c d)
    (sx : x :: xs <:+ ts) (sy : y :: ys <:+ ts) : x :: xs = y :: ys := by
  have eq := Result.ok_injective (h.hMasterBytes.symm.trans k.hMasterBytes)
  subst mb'
  have hx := h.hSeq
  have hy := k.hSeq
  rw [Transactions13] at hx hy
  apply unique_start (fun t : ObservedTransaction13 => PreInitClean pool mb t.1.before) sx sy
  · rw [hx.1]
    exact h.hClean
  · rw [hy.1]
    exact k.hClean
  · exact (checkpoint_tree_sequence_invariant_boundSZ_history h).1
  · exact (checkpoint_tree_sequence_invariant_boundSZ_history k).1

#print axioms master_suffix_unique

theorem checkpoint_tree_sequence_invariant_boundSZ
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsSZ (sp := sp) pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    ∃ (ckAt : Nat → Nat → List (Fin 8 → List Digest12)),
      ∀ (i : Nat) (hi : i < (initTx :: rest).length),
        ((initTx :: rest)[i]'hi).1.committed = true →
        ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
          (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
          (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
          (inputs : pair_forest.TerminalInputsV1),
          ((initTx :: rest)[i]'hi).1.instructions[j]'hj = .call ix infos sg b a ok body →
          ix.program_id = pool →
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
          terminalPoolBytes inputs.request = masterBytes →
          ∃ (snap : LeafProvenanceSnapshotBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by

  obtain ⟨ck, _, lookup⟩ := checkpoint_tree_sequence_invariant_boundSZ_replay h
  exact ⟨ck, lookup⟩

#print axioms checkpoint_tree_sequence_invariant_boundSZ_replay
#print axioms checkpoint_tree_sequence_invariant_boundSZ

end AspisE2E.F16BoundCorollary.PortS

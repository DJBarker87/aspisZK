import E2ELeafProvenanceInvariant
import E2EPoolPoseidonBridge

/-!
# E2EF16BoundCorollary — Strengthened Root-Bound M-F1-6 Corollary (Closing `REFINE=PARTIAL` Item (a))

## Why this corollary is needed (note for M-F1-6)

In M-F1-6 (`codex/e2e-f16-20261209` `b1151deb739`, `proofs/end-to-end/E2ELeafProvenanceInvariant.lean`),
the literal exported definition `LeafEventFromRoot` (`L4296-L4329`) existentializes `(accounts, data)`
separately from the root `r : Execution21`, omitting five binding equalities that M-F1-6's proof body
(`thread21_leaf_provenance_invariant`, `L4506-L4532`, and `deposit_load_extract`, `L483-L486`) already
witnesses:
1. `r = .call ix infos sg b a ok body`,
2. `ix.program_id = pool`,
3. `accounts = infos`,
4. `data = ix.data.slice`, and
5. (for `.deposit`) `pair_forest.decode_pair_forest_deposit_instruction_v1 ix.data.slice = .ok (.Ok drv)`.

Similarly, M-F1-6's literal `LeafProvenanceSnapshot` omits canonicality of the recorded snapshot leaves
(`∀ i leaf, leaf ∈ snap.laneLeaves i → CanonicalWords11 leaf`), even though M-F1-6's inductive invariant
`PoolTreeStateInv.eventsCanonical` + `PoolTreeStateInv.leavesFromEvents` already maintains it at every step.
M-F1-6's literal statement should be tightened to export these five root-call binding equalities and leaf
canonicality directly.

## What this module proves

Importing M-F1-6 (`E2ELeafProvenanceInvariant`) directly, this module proves the strengthened corollary
`checkpoint_tree_sequence_invariant_bound` from M-F1-6's exact premises (`F16SequenceHyps`) and M-F1-6's
step theorems (`initialize_establishes_tree_inv`, `initialize_later_preserves_tree_inv`,
`deposit_preserves_tree_inv`, `checkpoint_preserves_tree_inv`, `terminal_preserves_tree_inv`,
`nonPool_preserves_tree_inv`, `preprocess_preserves_tree_inv`, `failed_preserves_tree_inv`,
`poolRootSourceF16_of_entrypoint`), producing:
- a concrete checkpoint table `ckAt : Nat → Nat → List (Fin 8 → List Digest12)` built directly from
  the recorded checkpoint snapshots `snProvs`,
- `LeafProvenanceSnapshotBound` with `hLeavesCanon` and `LeafEventFromRootBound` (all 5 root-call
  binding equalities proved), and
- automatic discharge of `EntryOwner8` / `EntryData` on every committed terminal root targeting `masterBytes`
  directly from `RootClassF16P` + `hInitMagic` (eliminating `TerminalRootExecutes` / `hTermExec`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.F16BoundCorollary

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

/-! ## 1. Root-Bound Leaf Provenance Types (Over M-F1-6's Actual Types) -/

/-- Root-bound strengthening of M-F1-6's `LeafEventFromRoot`, exporting the 5 root-call binding
equalities already witnessed inside M-F1-6's proof body (`r = .call ix infos ...`,
`ix.program_id = pool`, `accounts = infos`, `data = ix.data.slice`, and for `.deposit`
`decode_pair_forest_deposit_instruction_v1 ix.data.slice = .ok (.Ok drv)`). -/
def LeafEventFromRootBound (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) (ev : InsertedLeafEvent) : Prop :=
  r.RootSuccess ∧
  ∃ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
    r = .call ix infos sg b a ok body ∧
    ix.program_id = pool ∧
    match ev with
    | .deposit lane ownerKey amount assetId salt commitment leaf _ _ _ =>
      ∃ (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.DepositInputsV1) (drv : deposit.DepositRequestV1)
        (a0 : solana_account_info.AccountInfo),
        depositTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log) ∧
        pair_forest.load_deposit_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        pair_forest.decode_pair_forest_deposit_instruction_v1 ix.data.slice = .ok (.Ok drv) ∧
        Slice.index_usize infos 0#usize = .ok a0 ∧ a0.key = master ∧
        drv.owner_key = ownerKey ∧ drv.amount = amount ∧
        inputs.master.identity.asset_id = assetId ∧ drv.salt = salt ∧
        aspis_statement.pool_v1.format.pool_v1_note_commitment drv.owner_key drv.amount inputs.master.identity.asset_id drv.salt = .ok commitment ∧
        aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_deposit_lane_v1 commitment =
          .ok (.Ok (UScalar.ofNatCore lane.val (by scalar_tac))) ∧
        (∃ w, aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w) ∧
              aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf))
    | .terminalTransfer lane pub _ _ =>
      ∃ (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        run solana pool infos ix.data.slice slot rent r0 [] = .ok ((.Ok (), r1), log) ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        terminalPoolBytes inputs.request = masterBytes ∧
        inputs.request.public = .PrivateTransfer pub ∧
        inputs.output_lane.val = lane.val
    | .terminalWithdrawal lane pub _ _ =>
      ∃ (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        run solana pool infos ix.data.slice slot rent r0 [] = .ok ((.Ok (), r1), log) ∧
        pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
        terminalPoolBytes inputs.request = masterBytes ∧
        inputs.request.public = .Withdrawal pub ∧
        inputs.output_lane.val = lane.val

/-- `LeafEventFromRootBound` strictly implies M-F1-6's literal `LeafEventFromRoot`. -/
theorem leafEventFromRootBound_to_f16 {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {r : Execution21} {ev : InsertedLeafEvent}
    (h : LeafEventFromRootBound pool master masterBytes r ev) :
    LeafEventFromRoot pool master masterBytes r ev := by
  rcases h with ⟨hSucc, ix, infos, sg, b, a, ok, body, _, _, hEv⟩
  refine ⟨hSucc, ?_⟩
  cases ev with
  | deposit lane ownerKey amount assetId salt commitment leaf hC hL hP =>
    rcases hEv with ⟨rent, r0, r1, log, inputs, drv, a0, hTr, hLoad, _, hA0, hM, hO, hAmt, hAs, hS, hComm, hLane, hPair⟩
    exact ⟨infos, ix.data.slice, rent, r0, r1, log, inputs, drv, a0,
      hTr, hLoad, hA0, hM, hO, hAmt, hAs, hS, hComm, hLane, hPair⟩
  | terminalTransfer lane pub leaf hP =>
    rcases hEv with ⟨slot, rent, r0, r1, log, inputs, hRun, hLoad, hMaster, hPub, hLane⟩
    exact ⟨infos, ix.data.slice, slot, rent, r0, r1, log, inputs, hRun, hLoad, hMaster, hPub, hLane⟩
  | terminalWithdrawal lane pub leaf hP =>
    rcases hEv with ⟨slot, rent, r0, r1, log, inputs, hRun, hLoad, hMaster, hPub, hLane⟩
    exact ⟨infos, ix.data.slice, slot, rent, r0, r1, log, inputs, hRun, hLoad, hMaster, hPub, hLane⟩

/-- Root-bound provenance witness for a committed leaf insertion event at `(txIdx, rootIdx)`. -/
structure LeafEventProvenanceBound (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) where
  txIdx : Nat
  rootIdx : Nat
  txLt : txIdx < ts.length
  txCommitted : (ts[txIdx]'txLt).1.committed = true
  rootLt : rootIdx < (ts[txIdx]'txLt).1.instructions.length
  ev : InsertedLeafEvent
  hFromRoot : LeafEventFromRootBound pool master masterBytes
    ((ts[txIdx]'txLt).1.instructions[rootIdx]'rootLt) ev

private def LeafEventProvenanceBound.weakenPrefix {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafEventProvenanceBound pool master masterBytes ts1) :
    LeafEventProvenanceBound pool master masterBytes (ts1 ++ ts2) where
  txIdx := p.txIdx
  rootIdx := p.rootIdx
  txLt := Nat.lt_of_lt_of_le p.txLt (by simp)
  txCommitted := by simpa [List.getElem_append_left p.txLt] using p.txCommitted
  rootLt := by simpa [List.getElem_append_left p.txLt] using p.rootLt
  ev := p.ev
  hFromRoot := by simpa [List.getElem_append_left p.txLt] using p.hFromRoot

/-- Root-bound checkpoint snapshot provenance record, also exporting `hLeavesCanon` (proved from
M-F1-6's `PoolTreeStateInv.eventsCanonical` + `leavesFromEvents`). -/
structure LeafProvenanceSnapshotBound (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (ts : List ObservedTransaction13) where
  txIdx : Nat
  rootIdx : Nat
  txLt : txIdx < ts.length
  txCommitted : (ts[txIdx]'txLt).1.committed = true
  rootLt : rootIdx < (ts[txIdx]'txLt).1.instructions.length
  snap : RecordedForestSnapshot pool master
  hLeavesCanon : ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ snap.laneLeaves i → CanonicalWords11 leaf
  hLeavesProvenance : ∀ (i : Fin 8) (leaf : Digest12), leaf ∈ snap.laneLeaves i →
    ∃ (evProv : LeafEventProvenanceBound pool master masterBytes ts),
      (evProv.txIdx < txIdx ∨ (evProv.txIdx = txIdx ∧ evProv.rootIdx < rootIdx)) ∧
      evProv.ev.lane = i ∧ evProv.ev.pairLeaf = leaf

private def LeafProvenanceSnapshotBound.weakenPrefix {pool master : solana_pubkey.Pubkey}
    {masterBytes : Array U8 32#usize} {ts1 ts2 : List ObservedTransaction13}
    (p : LeafProvenanceSnapshotBound pool master masterBytes ts1) :
    LeafProvenanceSnapshotBound pool master masterBytes (ts1 ++ ts2) where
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

/-! ## 2. Exact M-F1-6 Premises Bundle (`F16SequenceHyps`) -/

/-- Exact premises of M-F1-6's `checkpoint_tree_sequence_invariant`
(`E2ELeafProvenanceInvariant.lean:4616-4684`, `codex/e2e-f16-20261209` `b1151deb739`),
bundled with zero extra assumptions. -/
structure F16SequenceHyps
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
  verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke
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
  zeroAssign : ForeignZeroAssignCpi pool u s v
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
  hInitProc : processAt7 initEnv pool initInfos initIx.data.slice = .ok (.Ok ())
  hInitFaith : AspisContracts.RuntimeFaithfulPool33 initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot
  hInitBounds : ∀ log, processTraceAt7 initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    WriteLogInBounds32 u s v w lamportPost initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool cellBytes cellLamports u s v w lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool system cellBytes cellLamports u s v w lamportPost t

/-! ## 3. Strengthened `Thread21` Induction Exporting Root-Call Bindings & Leaf Canonicality -/

private theorem rootClass_pool_call_entry
    {pool : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {sg : List solana_pubkey.Pubkey} {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hClass : RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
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

/-- Strengthened root-sequence induction (`Thread21`), identical to M-F1-6's
`thread21_leaf_provenance_invariant` except that it preserves:
1. `LeafEventFromRootBound` (all 5 root-call binding equalities),
2. `∀ i leaf, leaf ∈ sn.laneLeaves i → CanonicalWords11 leaf` (from `hInvR.eventsCanonical`), and
3. direct terminal lookup for any `.call ix infos ...` with `ix.program_id = pool` and
   `load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)` (discharging
   `EntryOwner8`/`EntryData` from `RootClassF16P`). -/
theorem thread21_leaf_provenance_invariant_bound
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
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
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
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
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
      RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
        pool cellBytes cellLamports u s v w lamportPost r)
    (laneLeaves0 : Fin 8 → List Digest12)
    (events0 : List InsertedLeafEvent)
    (snapshots0 : List (RecordedForestSnapshot pool master))
    (hInv0 : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 entry) :
    ∃ (laneLeavesEnd : Fin 8 → List Digest12)
      (addedEvs : List (Nat × InsertedLeafEvent))
      (addedSnaps : List (Nat × RecordedForestSnapshot pool master)),
      (∀ p ∈ addedEvs, ∃ hlt : p.1 < rs.length,
        LeafEventFromRootBound pool master masterBytes (rs[p.1]'hlt) p.2) ∧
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
    refine ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h), hInv0, ?_⟩
    intro j hj; simp at hj
  | cons r rest b a link hTail ih =>
    have hInvR : PoolTreeStateInv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0 r.pre := by
      rw [link]; exact hInv0
    have hClassR := hRoots r List.mem_cons_self
    have hStepR : ∃ (lMid : Fin 8 → List Digest12) (evR : List InsertedLeafEvent)
        (snR : List (RecordedForestSnapshot pool master)),
        (∀ ev ∈ evR, LeafEventFromRootBound pool master masterBytes r ev) ∧
        (∀ sn ∈ snR,
          (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ sn.laneLeaves i → CanonicalWords11 leaf) ∧
          (∀ (i : Fin 8) (leaf : Digest12), leaf ∈ sn.laneLeaves i →
            ∃ ev ∈ events0, ev.lane = i ∧ ev.pairLeaf = leaf)) ∧
        PoolTreeStateInv pool master masterBytes laneKeys lMid (evR ++ events0) (snR ++ snapshots0) r.post := by
      cases hClassR with
      | nonPoolRoot ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate =>
        exact ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h),
          by simpa only [Execution21.post, List.nil_append, hAll.1, ↓reduceIte] using
            nonPool_preserves_tree_inv pool master masterBytes laneKeys laneLeaves0 events0 snapshots0
              ix infos sg b' a' ok body hNe hAll hEp hAtom hZero hGate hInvR⟩
      | poolRoot env _ hSucc hEp hAppR =>
        have hSrc := poolRootSourceF16_of_entrypoint env pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellBytes cellLamports lamportsCarried r hEp
        cases hSrc with
        | «initialize» ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          exact ⟨laneLeaves0, [], [], (fun _ h => nomatch h), (fun _ h => nomatch h),
            initialize_later_preserves_tree_inv pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR⟩
        | deposit ix infos sg b' a' ok body hEq hProg rent _ r0 r1 log hT hF hB hEO hED =>
          obtain ⟨lMid, evR, hEvSpec, hInvPost⟩ :=
            deposit_preserves_tree_inv pool token system master masterBytes hMasterBytes
              eqRow bytesRow cellBytes carried builders tokenId hPoolNeSys hPoolNeTok u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨lMid, evR, [], ?_, (fun _ h => nomatch h), hInvPost⟩
          intro ev hev
          obtain ⟨inputs, drv, a0, comm, leaf, lid, hLt, hC, hDL, hPair, hLd, hDrv, hA0, hA0M, rfl⟩ := hEvSpec ev hev
          exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
            rent, r0, r1, log, inputs, drv, a0, hT, hLd, hDrv, hA0, hA0M, rfl, rfl, rfl, rfl, hC, hDL, hPair⟩
        | checkpoint ix infos _ _ _ _ _ _ _ rent _ r0 r1 log hT hF hB hEO hED =>
          obtain ⟨snR, hSnLeaves, hInvPost⟩ :=
            checkpoint_preserves_tree_inv pool system master masterBytes hMasterBytes
              eqRow bytesRow boxFromVec cellBytes carried builders hPoolNeSys u s v w
              ownerRow zeroAssign writeData writeFrame r hSucc infos ix.data.slice rent r0 r1 log hT hF hB hEO hED
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨laneLeaves0, [], snR, (fun _ h => nomatch h), ?_, hInvPost⟩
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
        | terminal ix infos sg b' a' ok body hEq hProg clock rent hClock hRent r0 r1 log hT hF hB hEO hED =>
          obtain ⟨_, lMid, evR, hEvSpec, hInvPost⟩ :=
            terminal_preserves_tree_inv pool token system master masterBytes hMasterBytes
              eqRow bytesRow clone metas invoke verifierBoundary cellBytes carried builders
              tokenId hPoolNeSys hPoolNeTok u s v w ownerRow zeroAssign verifierFrame writeData writeFrame
              r hSucc env ix infos sg b' a' ok body hEq hProg infos ix.data.slice clock clock.slot rent
              hClock hRent rfl rfl rfl r0 r1 log hT hF hB hEO hED hAppR
              laneKeys laneLeaves0 events0 snapshots0 hInvR
          refine ⟨lMid, evR, [], ?_, (fun _ h => nomatch h), hInvPost⟩
          intro ev hev
          obtain ⟨inputs, hLt, hLd, hPB, hCase⟩ := hEvSpec ev hev
          rcases hCase with ⟨pub, hPub, rfl⟩ | ⟨pub, hPub, rfl⟩
          · exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
              clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
          · exact ⟨hSucc, ix, infos, sg, b', a', ok, body, hEq, hProg,
              clock.slot, rent, r0, r1, log, inputs, hT, hLd, hPB, hPub, rfl⟩
    obtain ⟨lMid, evR, snR, hEvR, hSnR, hInvMid⟩ := hStepR
    obtain ⟨lEnd, evTail, snTail, hEvTail, hSnTail, hInvEnd, hTermTail⟩ :=
      ih (fun x hx => hRoots x (List.mem_cons_of_mem r hx)) lMid (evR ++ events0) (snR ++ snapshots0) hInvMid
    let addedEvs : List (Nat × InsertedLeafEvent) :=
      evTail.map (fun p => (p.1 + 1, p.2)) ++ evR.map (fun ev => (0, ev))
    let addedSnaps : List (Nat × RecordedForestSnapshot pool master) :=
      snTail.map (fun q => (q.1 + 1, q.2)) ++ snR.map (fun sn => (0, sn))
    refine ⟨lEnd, addedEvs, addedSnaps, ?_, ?_, ?_, ?_⟩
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
        obtain ⟨hEO, hED⟩ := rootClass_pool_call_entry hClassR hProg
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

/-! ## 4. Strengthened M-F1-6 Sequence Corollary (`checkpoint_tree_sequence_invariant_bound`) -/

/-- **Strengthened M-F1-6 Corollary (`checkpoint_tree_sequence_invariant_bound`)**:
Proved directly from M-F1-6's exact premises (`F16SequenceHyps`, ZERO extra hypotheses),
constructing the concrete checkpoint snapshot table `ckAt` from the sequence's recorded
`LeafProvenanceSnapshotBound` list and exporting:
- all 5 root-call binding equalities (`LeafEventFromRootBound`),
- snapshot leaf canonicality (`hLeavesCanon`), and
- automatic terminal-root anchor lookup for every committed Pool `.call` root decoding as a
  terminal targeting `masterBytes` (eliminating `LeafEventFromRootBound` and `TerminalRootExecutes`
  as unproved bridges in `E2EPoolLedgerRefinement`). -/
theorem checkpoint_tree_sequence_invariant_bound
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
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
          ∃ (snap : LeafProvenanceSnapshotBound pool master masterBytes (initTx :: rest)),
            (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
            snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx ∧
            snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
            snap.snap.checkpointSeq = terminalAnchorSeq inputs.request := by
  have hPoolNeSys0 : pool ≠ system := h.hPoolNeSys system h.systemId
  obtain ⟨initRent, initLog, hInitRent, hInitTrace, hInitFaithful, hInitBounds30⟩ :=
    initialize_of_entrypoint_magic h.initEnv pool h.u h.s h.v h.w h.lamportPost h.initRoot h.initIx h.initInfos
      h.hInitProc h.hInitFaith h.hInitBounds h.hInitMagic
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
    obtain ⟨laneKeys, _, hInvAfterInitRoot⟩ :=
      initialize_establishes_tree_inv pool token system master masterBytes h.hMasterBytes h.eqRow h.builders h.tokenId
        h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.ownerRow h.zeroAssign h.writeData h.writeFrame h.initRoot h.hInitSucc
        h.initInfos h.initIx.data.slice initRent () () initLog hInitTrace hInitFaithful hInitBounds30
        (h.hInitCopy initRent initLog hInitRent hInitTrace) h.hInitMasterKey hCleanRoot
    obtain ⟨lInitEnd, evInitTail, snInitTail, hEvInitTail, hSnInitTail, hInvInitAfter, hTermInitTail⟩ :=
      thread21_leaf_provenance_invariant_bound pool token system master masterBytes h.hMasterBytes
        h.eqRow h.bytesRow h.boxFromVec h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        cellBytes h.carried cellLamports h.lamportsCarried h.builders
        h.systemId h.tokenId h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.lamportPost h.ownerRow h.zeroAssign
        h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame h.writeData h.writeFrame h.lamportBoundary
        laneKeys h.initTail h.initRoot.post initTx.1.after hInitTailThread h.hInitTailRoots
        (fun _ => []) [] [] hInvAfterInitRoot
    let evProvs0 : List (LeafEventProvenanceBound pool master masterBytes [initTx]) :=
      evInitTail.attach.map (fun ⟨p, hp⟩ =>
        let hlt := (hEvInitTail p hp).1
        { txIdx := 0, rootIdx := p.1 + 1, txLt := by simp, txCommitted := by simp [h.hInitCommitted]
          rootLt := by simp [h.hInitInsts, hlt]
          ev := p.2
          hFromRoot := by simpa [h.hInitInsts] using (hEvInitTail p hp).2 })
    let snProvs0 : List (LeafProvenanceSnapshotBound pool master masterBytes [initTx]) :=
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
    have hEvMap0 : evProvs0.map LeafEventProvenanceBound.ev = evInitTail.map Prod.snd := by
      simp only [evProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this evInitTail
    have hSnMap0 : snProvs0.map LeafProvenanceSnapshotBound.snap = snInitTail.map Prod.snd := by
      simp only [snProvs0, List.map_map, Function.comp_def]
      have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
        intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
      exact this snInitTail
    have hInvBase : PoolTreeStateInv pool master masterBytes laneKeys lInitEnd
        (evProvs0.map LeafEventProvenanceBound.ev) (snProvs0.map LeafProvenanceSnapshotBound.snap) initTx.1.after := by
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
        (∀ t ∈ rs', TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
          pool system cellBytes cellLamports h.u h.s h.v h.w h.lamportPost t) →
        ∃ (lCur : Fin 8 → List Digest12)
          (evProvs : List (LeafEventProvenanceBound pool master masterBytes (initTx :: rs')))
          (snProvs : List (LeafProvenanceSnapshotBound pool master masterBytes (initTx :: rs'))),
          PoolTreeStateInv pool master masterBytes laneKeys lCur
            (evProvs.map LeafEventProvenanceBound.ev) (snProvs.map LeafProvenanceSnapshotBound.snap) endSt ∧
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
        exact ⟨lInitEnd, evProvs0, snProvs0, hInvBase, hBaseTerm⟩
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
        obtain ⟨lMid, evPref, snPref, hInvMid, hPrefTerm⟩ := ih mid hPrefSeq
          (fun t ht => hRC t (List.mem_append_left _ ht))
        have hTxClass := hRC tx (List.mem_append_right _ List.mem_cons_self)
        cases hTxClass with
        | failed hFailed hRow =>
          have hOutEq : tx.1.after = tx.1.rolledBack := by simp [Transaction21.after, hFailed]
          have hInvEnd : PoolTreeStateInv pool master masterBytes laneKeys lMid
              (evPref.map LeafEventProvenanceBound.ev) (snPref.map LeafProvenanceSnapshotBound.snap) endSt := by
            rw [← hTxAfter, hOutEq]
            exact failed_preserves_tree_inv pool system master masterBytes hPoolNeSys0 laneKeys lMid _ _
              tx.1 hRow (hTxBefore ▸ hInvMid)
          refine ⟨lMid, evPref.map LeafEventProvenanceBound.weakenPrefix,
            snPref.map LeafProvenanceSnapshotBound.weakenPrefix, ?_, ?_⟩
          · simpa [List.map_map, Function.comp_def, LeafEventProvenanceBound.weakenPrefix,
              LeafProvenanceSnapshotBound.weakenPrefix] using hInvEnd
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
          obtain ⟨lAfter, addedEvs, addedSnaps, hAddedEvs, hAddedSnaps, hInvAfter, hTxTerm⟩ :=
            thread21_leaf_provenance_invariant_bound pool token system master masterBytes h.hMasterBytes
              h.eqRow h.bytesRow h.boxFromVec h.clone h.metas h.createExecute h.createBoundary
              h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
              cellBytes h.carried cellLamports h.lamportsCarried h.builders
              h.systemId h.tokenId h.hPoolNeSys h.hPoolNeTok h.u h.s h.v h.w h.lamportPost h.ownerRow h.zeroAssign
              h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame h.writeData h.writeFrame h.lamportBoundary
              laneKeys tx.1.instructions tx.1.entry tx.1.after hThread
              hRoots lMid
              (evPref.map LeafEventProvenanceBound.ev) (snPref.map LeafProvenanceSnapshotBound.snap) hInvEntry
          let txIdxNow := (initTx :: pref).length
          let newEvProvs : List (LeafEventProvenanceBound pool master masterBytes ((initTx :: pref) ++ [tx])) :=
            addedEvs.attach.map (fun ⟨p, hp⟩ =>
              let hlt := (hAddedEvs p hp).1
              { txIdx := txIdxNow, rootIdx := p.1
                txLt := by simp [txIdxNow]
                txCommitted := by simp [txIdxNow, hCommitted]
                rootLt := by simpa [txIdxNow] using hlt
                ev := p.2
                hFromRoot := by simpa [txIdxNow] using (hAddedEvs p hp).2 })
          let newSnProvs : List (LeafProvenanceSnapshotBound pool master masterBytes ((initTx :: pref) ++ [tx])) :=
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
          refine ⟨lAfter, newEvProvs ++ evPref.map LeafEventProvenanceBound.weakenPrefix,
            newSnProvs ++ snPref.map LeafProvenanceSnapshotBound.weakenPrefix, ?_, ?_⟩
          · have hEM : (newEvProvs ++ evPref.map LeafEventProvenanceBound.weakenPrefix).map LeafEventProvenanceBound.ev =
                addedEvs.map Prod.snd ++ evPref.map LeafEventProvenanceBound.ev := by
              simp only [List.map_append, newEvProvs, List.map_map, Function.comp_def, LeafEventProvenanceBound.weakenPrefix]
              congr 1
              have : ∀ l : List (Nat × InsertedLeafEvent), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
                intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
              exact this addedEvs
            have hSM : (newSnProvs ++ snPref.map LeafProvenanceSnapshotBound.weakenPrefix).map LeafProvenanceSnapshotBound.snap =
                addedSnaps.map Prod.snd ++ snPref.map LeafProvenanceSnapshotBound.snap := by
              simp only [List.map_append, newSnProvs, List.map_map, Function.comp_def, LeafProvenanceSnapshotBound.weakenPrefix]
              congr 1
              have : ∀ l : List (Nat × RecordedForestSnapshot pool master), (l.attach.map fun x => x.1.2) = l.map Prod.snd := by
                intro l; induction l with | nil => rfl | cons x xs ihL => simp [List.map_map, Function.comp_def, ihL]
              exact this addedSnaps
            change PoolTreeStateInv pool master masterBytes laneKeys lAfter
              ((newEvProvs ++ evPref.map LeafEventProvenanceBound.weakenPrefix).map LeafEventProvenanceBound.ev)
              ((newSnProvs ++ snPref.map LeafProvenanceSnapshotBound.weakenPrefix).map LeafProvenanceSnapshotBound.snap) endSt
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
    obtain ⟨_, _, snProvs, _, hGoal⟩ := hInd rest after hRestSeq h.hRestClass
    -- Construct the concrete checkpoint table `ckAt` directly from `snProvs`!
    let ckAt : Nat → Nat → List (Fin 8 → List Digest12) :=
      fun ti ri => (snProvs.filter (fun s => decide (s.txIdx = ti ∧ s.rootIdx = ri))).map (fun s => s.snap.laneLeaves)
    refine ⟨ckAt, ?_⟩
    intro i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
    obtain ⟨snap, hSnapMem, hOrd, hRoot, hSeqEq⟩ :=
      hGoal i hi hComm j hj ix infos sg b a ok body inputs hREq hProg hLoad hTgt
    have hInCk : snap.snap.laneLeaves ∈ ckAt snap.txIdx snap.rootIdx := by
      unfold ckAt
      exact List.mem_map.mpr ⟨snap, List.mem_filter.mpr ⟨hSnapMem, by simp⟩, rfl⟩
    exact ⟨snap, hOrd, hInCk, hRoot, hSeqEq⟩

#print axioms leafEventFromRootBound_to_f16
#print axioms thread21_leaf_provenance_invariant_bound
#print axioms checkpoint_tree_sequence_invariant_bound

end AspisE2E.F16BoundCorollary
end

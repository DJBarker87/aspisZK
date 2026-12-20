import E2EPortHM2Z6
import E2EPortHG4

/-!
# E2EPortHM2Z7: `E2EPortHG4`: `F16SequenceHypsNoG4Z` and its dependants without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G4
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.LaneBytesCarried AspisE2E.F16HostParam
open AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody
open AspisE2E.Assembly.DS AspisE2E.Assembly AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.Accept
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisSequenceInvariants.PoolSeq4.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Class.PortS AspisE2E.AsmGlue.Custody.PortS AspisE2E.AsmGlue.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
open AspisE2E.PoolCostF.PortS

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 2. Obligation 1: `S2Entry.domain a3` from successful `snapshot` and `OwnedAccount.data` -/

/-- **G4 PROVED at world `H`.**  On the good event `∃ coins, ¬ BadExtractV D d adv kV H coins`,
`TerminalRootAppendSoundS (oracleSpec dc lc H)` is DERIVED from the adopted rows (`ContractAny`,
`eqRow`, `clone`, `metas`, `carried`, `borrow`, `deref`, `carrierFaithfulAt` pinned to the root's own
forward run) and the identification premise `RootCallIdentifiedAt` for the root's own `env`. -/
theorem terminalRootAppendSoundS_of_carrierFaithfulAtZ
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (cellBytes2 : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes2)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21)
    (hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins)
    (hCarrier : RootCarrierFaithful dc lc cellBytes1 cellBytes2 H env pool r)
    (hId : RootCallIdentifiedAt dc lc H (campaignRunsV D d adv kV H) env pool r) :
    TerminalRootAppendSoundS (oracleSpec dc lc H) env pool masterBytes r := by
  cases r with
  | atom _ _ => trivial
  | seq _ _ => trivial
  | call ix infos sg b a ok body =>
    intro hProg clock rent inputs layout marker plan feePlan created rt1 l1 verified host1 l2 result
      hClock hRent hLoad _ hPrep hVer hAuth
    obtain ⟨cpiIx, cpiInfos, answer, ai2, c, hLog, hLane, hCpiLane, hOwned, hCProg, hCData, hCall⟩ :=
      verifyTraceS_oracle_call_lane metas clone dc lc H pool infos inputs layout clock.slot
        verified host1 l1 l2 hVer
    have hCtx : RootCallCtx dc lc H env pool infos ix.data.slice c :=
      ⟨clock, rent, inputs, layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2,
        cpiIx, cpiInfos, answer, hClock, hRent, hLoad, hPrep, hVer, hLog, hOwned, hCProg, hCData⟩
    -- Campaign submission & extraction at `c`
    obtain ⟨run, hRunMem, hRunCtx⟩ := hId hProg c hCtx
    obtain ⟨_, bytes, _, _, hStage, _⟩ := id hCall
    obtain ⟨hVerdict, _, _⟩ := stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes hStage
    obtain ⟨coins, hNoBad⟩ := hGood
    have hReply : run.reply = true :=
      (campaignRunsV_reply D d adv kV H run hRunMem).trans (hRunCtx ▸ hVerdict)
    obtain ⟨w, decoded, _, hDec, hRsp⟩ :=
      extractOut_valid_of_not_rustFails D d (campaignRunsV D d adv kV H) coins hNoBad run hRunMem hReply
    have hImg : EntryImage c (callerImage d c) :=
      (stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes hStage).2.2
    have hEx : ExtractedCtx c := ⟨callerImage d c, decoded, w, hImg, hRunCtx ▸ hDec, hRsp⟩
    -- SharedLane from `carrierFaithfulAt`
    have hCF := hCarrier hProg clock rent inputs layout marker plan feePlan created rt1 l1 verified
      host1 l2 cpiIx cpiInfos answer hClock hRent hLoad hPrep hVer hLog
    have hShared : SharedLane infos c :=
      sharedLane_of_carrierFaithfulAt dc lc H cellBytes1 refBytes cellBytes2 carried borrow deref
        eqRow clone pool infos inputs rent layout marker plan feePlan created rt1 l1 cpiInfos ai2 c
        bytes hPrep hLane hCpiLane hOwned hStage hCF
    exact terminalAppendVerified_of_verifiedCallAt D ContractAny H pool infos ix.data.slice
      inputs verified result c hLoad hAuth hCall hEx hShared

/-! ## 7. G4-free, zero-real-host headline (`e2e_funds_theorem_native_porth2_noG4Z`) -/

/-- `F16SequenceHypsSZ (oracleSpec dc lc H)` with G4 (`TerminalRootAppendSoundS`) REPLACED by the
adopted row `RootCarrierFaithful` (`carrierFaithfulAt` pinned to the root's own forward run) and the
identification-only premise `RootCallIdentifiedAt`. -/
structure F16SequenceHypsNoG4Z (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (H : Bytes → State) (runs : List (Submission Bytes State EntryContext Bool))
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
  verifierBoundary : VRBoundary (oracleSpec dc lc H).vr invoke
  carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes
  lamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports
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
  hInitProc : processAt7V (oracleSpec dc lc H).host initEnv pool initInfos initIx.data.slice = .ok (.Ok ())
  hInitFaith : RuntimeFaithfulPool33S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot
  hInitBounds : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    WriteLogInBounds32 u s v w lamportPost initRoot.pre log
  hInitZ32 : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    ZeroAssignCpiLog32 pool u s v w lamportPost initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16PS (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool u s v w lamportPost env r')
      pool cellBytes cellLamports u s v w lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16PS (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool u s v w lamportPost env r')
      pool system cellBytes cellLamports u s v w lamportPost t

private theorem rootClassF16PS_map_extra {sp : TerminalSpec}
    {P Q : InvocationSyscalls7 → Execution21 → Prop}
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (hImp : ∀ env r', P env r' → Q env r')
    (h : RootClassF16PS sp P pool cellBytes cellLamports u s v w lp r) :
    RootClassF16PS sp Q pool cellBytes cellLamports u s v w lp r := by
  cases h with
  | poolRoot env _ hSucc hEp hExtra => exact .poolRoot env r hSucc hEp (hImp env r hExtra)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

private theorem txClassF16PS_map_extra {sp : TerminalSpec}
    {P Q : InvocationSyscalls7 → Execution21 → Prop}
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (hImp : ∀ env r', P env r' → Q env r')
    (h : TxClassF16PS sp P pool sys cellBytes cellLamports u s v w lp t) :
    TxClassF16PS sp Q pool sys cellBytes cellLamports u s v w lp t := by
  cases h with
  | committed hC hPre hTh hRoots =>
    exact .committed hC hPre hTh (fun r hr => rootClassF16PS_map_extra hImp (hRoots r hr))
  | failed hF hRow => exact .failed hF hRow

/-- On `∃ coins, ¬ BadExtractV D d adv kV H coins`, `F16SequenceHypsNoG4Z` upgrades to
`F16SequenceHypsSZ (oracleSpec dc lc H)` with G4 (`TerminalRootAppendSoundS`) proved! -/
def F16SequenceHypsNoG4Z.toF16
    {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {H : Bytes → State}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
      pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins) :
    F16SequenceHypsSZ (oracleSpec dc lc H) pool token system master masterBytes
      cellBytes cellLamports initTx rest before after where
  hMasterBytes := h.hMasterBytes
  eqRow := h.eqRow
  bytesRow := h.bytesRow
  boxFromVec := h.boxFromVec
  clone := h.clone
  metas := h.metas
  createExecute := h.createExecute
  createBoundary := h.createBoundary
  createMeta := h.createMeta
  allocateMeta := h.allocateMeta
  assignMeta := h.assignMeta
  transferMeta := h.transferMeta
  invoke := h.invoke
  verifierBoundary := h.verifierBoundary
  carried := h.carried
  lamportsCarried := h.lamportsCarried
  builders := h.builders
  systemId := h.systemId
  tokenId := h.tokenId
  hPoolNeSys := h.hPoolNeSys
  hPoolNeTok := h.hPoolNeTok
  u := h.u
  s := h.s
  v := h.v
  w := h.w
  lamportPost := h.lamportPost
  ownerRow := h.ownerRow
  unsignedFrame := h.unsignedFrame
  signedFrame := h.signedFrame
  createFrame := h.createFrame
  verifierFrame := h.verifierFrame
  writeData := h.writeData
  writeFrame := h.writeFrame
  lamportBoundary := h.lamportBoundary
  hSeq := h.hSeq
  hClean := h.hClean
  initRoot := h.initRoot
  initTail := h.initTail
  hInitCommitted := h.hInitCommitted
  hInitPreprocess := h.hInitPreprocess
  hInitInsts := h.hInitInsts
  hInitThread := h.hInitThread
  initEnv := h.initEnv
  initIx := h.initIx
  initInfos := h.initInfos
  initSg := h.initSg
  initB := h.initB
  initA := h.initA
  initOk := h.initOk
  initBody := h.initBody
  hInitEq := h.hInitEq
  hInitProg := h.hInitProg
  hInitSucc := h.hInitSucc
  hInitProc := h.hInitProc
  hInitFaith := h.hInitFaith
  hInitBounds := h.hInitBounds
  hInitZ32 := h.hInitZ32
  hInitMagic := h.hInitMagic
  hInitCopy := h.hInitCopy
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := fun r hr =>
    rootClassF16PS_map_extra
      (fun env r' hEx => ⟨terminalRootAppendSoundS_of_carrierFaithfulAtZ D d ContractAny adv kV
        dc lc H cellBytes1 refBytes cellBytes h.carried borrow deref h.eqRow h.clone h.metas
        env pool masterBytes r' hGood hEx.1 hEx.2.1, hEx.2.2⟩)
      (h.hInitTailRoots r hr)
  hRestClass := fun t ht =>
    txClassF16PS_map_extra
      (fun env r' hEx => ⟨terminalRootAppendSoundS_of_carrierFaithfulAtZ D d ContractAny adv kV
        dc lc H cellBytes1 refBytes cellBytes h.carried borrow deref h.eqRow h.clone h.metas
        env pool masterBytes r' hGood hEx.1 hEx.2.1, hEx.2.2⟩)
      (h.hRestClass t ht)

/-- Acceptance half directly from `F16SequenceHypsNoG4Z` (no G4 needed): a Pool terminal root's
restated entrypoint premise yields its unique `RootCallCtx` with `RequestSubmittedAt`. -/
theorem callCtx_accepted_noG4Z {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    {env : InvocationSyscalls7} {ix : solana_instruction.Instruction}
    {infos : Slice solana_account_info.AccountInfo} {sg : List solana_pubkey.Pubkey}
    {b a : PhysicalAccountState} {ok : Bool} {body : Execution21}
    (hEp : PoolRootEntrypointF16S (oracleSpec dc lc H) env pool cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (.call ix infos sg b a ok body))
    {inputs : pair_forest.TerminalInputsV1}
    (hL : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) :
    ∃ c, RootCallCtx dc lc H env pool infos ix.data.slice c ∧
      AspisE2E.Close.RequestSubmittedAt H inputs.request c := by
  cases hEp with
  | mk ix' infos' sg' b' a' ok' body' hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
  cases hEq
  rcases processAt7_dispatch_faithful_f16S env pool infos ix.data.slice h.u h.s h.v h.w h.lamportPost _
      hProc hFaith with
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨rent, log30, hRent, _, _, hPl, _, _⟩ |
    ⟨rent, log30, hRent, _, _, hPl, _, _⟩ | ⟨clock, rent, log32, hClock, hRent, hRun32, hTr32, _, hF32, _⟩
  · exact absurd hL (AspisE2E.PoolDispatch32.initialize_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.checkpoint_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · exact absurd hL (AspisE2E.PoolDispatch32.deposit_load_terminal_ne solana pool infos ix.data.slice
      rent () () hPl inputs)
  · obtain ⟨log30, hRun30, _, _⟩ :=
      run32_to_run30_data_ownerS pool h.eqRow h.clone h.metas h.createExecute h.createBoundary
        h.createMeta h.allocateMeta h.assignMeta h.transferMeta h.invoke h.verifierBoundary
        h.u h.s h.v h.w h.lamportPost h.unsignedFrame h.signedFrame h.createFrame h.verifierFrame
        h.writeData h.lamportBoundary cellLamports h.lamportsCarried
        infos ix.data.slice clock.slot rent log32 _ hEL hRun32 hF32 (hBounds32 _ hTr32)
    unfold runS at hRun30
    obtain ⟨⟨⟨ans, sOut, hostOut⟩, lOut⟩, hTerm, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun30
    have hP := Prod.mk.inj (Result.ok_injective hRest)
    have hAnsOk : ans = .Ok () := (Prod.mk.inj hP.1).1
    subst hAnsOk
    obtain ⟨inputs', layout, marker, plan, feePlan, created, rt1, _, verified, host1, _, _,
        l1, l2, _, _, hL', hPrep, hVer, _, _, _⟩ :=
      terminal_source_stagesS solana pool infos ix.data.slice clock.slot rent () sOut hostOut lOut hTerm
    have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hL))
    subst hInEq
    obtain ⟨cpiIx, cpiInfos, answer, _, c, hLog, _, _, hOwned, hCProg, hCData, hCall⟩ :=
      verifyTraceS_oracle_call_lane h.metas h.clone dc lc H pool infos inputs' layout clock.slot
        verified host1 l1 l2 hVer
    exact ⟨c, ⟨clock, rent, inputs', layout, marker, plan, feePlan, created, rt1, l1, verified, host1, l2,
      cpiIx, cpiInfos, answer, hClock, hRent, hL, hPrep, hVer, hLog, hOwned, hCProg, hCData⟩,
      requestSubmittedAt_of_verifiedCallAt hCall⟩

/-- `F16SequenceHypsNoG4Z` already carries `TerminalCallsIdentifiedZ` (via `RootCallIdentifiedAt`),
hence derives `TerminalRootsSubmitted` (acceptance half of `hSubmitted`) directly! -/
theorem F16SequenceHypsNoG4Z.terminalRootsSubmitted
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG4Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    TerminalRootsSubmitted H pool masterBytes (initTx :: rest) runs := by
  have hId : TerminalCallsIdentifiedZ dc lc H runs pool masterBytes cellBytes cellLamports
      h.u h.s h.v h.w h.lamportPost (initTx :: rest) := by
    intro t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad _
    rcases List.mem_cons.mp ht with rfl | htr
    · rw [h.hInitInsts] at hMem
      rcases List.mem_cons.mp hMem with hEq | hTail
      · exfalso
        have hIx : ix = h.initIx := by
          have := h.hInitEq.symm.trans hEq.symm; cases this; rfl
        have hMagT := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad
        rw [hIx, h.hInitMagic] at hMagT
        have hB2 := congrArg (fun l => l[2]?) hMagT; simp at hB2
      · cases h.hInitTailRoots _ hTail with
        | poolRoot env _ _ hEp hEx => exact ⟨env, hEp, hEx.2.1 hProg⟩
        | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact absurd hProg hNe
    · cases h.hRestClass t htr with
      | failed hF _ => rw [hF] at hComm; cases hComm
      | committed _ _ _ hRoots =>
        cases hRoots _ hMem with
        | poolRoot env _ _ hEp hEx => exact ⟨env, hEp, hEx.2.1 hProg⟩
        | nonPoolRoot _ _ _ _ _ _ _ hNe _ _ _ _ _ => exact absurd hProg hNe
  intro t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad hMB
  obtain ⟨env, hEp, hCtxSub⟩ := hId t ht hComm ix infos sg b a ok body hMem hProg tInputs hLoad hMB
  obtain ⟨c, hCtx, hAcc⟩ := callCtx_accepted_noG4Z h hEp hLoad
  obtain ⟨r, hr, hrc⟩ := hCtxSub c hCtx
  exact ⟨r, hr, hrc.symm ▸ hAcc⟩

/-- Per-master record with NO real-host premises and NO G4 (`TerminalRootAppendSoundS`) premise. -/
structure MasterLedgerNoG4Z (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : (Bytes → State) → ObservedTransaction13
  rest : (Bytes → State) → List ObservedTransaction13
  before : (Bytes → State) → PhysicalAccountState
  after : (Bytes → State) → PhysicalAccountState
  hF16 : ∀ H, F16SequenceHypsNoG4Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system master masterBytes cellBytes cellLamports
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

/-- Checkpoint table of `MasterLedgerNoG4Z` at world `H`: on any `H` with a non-failing coin sample
(so G4 holds at `H`), `f16CheckpointTableSZ` of the upgraded world-`H` bundle; otherwise empty. -/
def MasterLedgerNoG4Z.ckTable {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG4Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports)
    (H : Bytes → State) : Nat → Nat → List (Fin 8 → List Digest12) :=
  if hGood : ∃ coins, ¬ BadExtractV D d adv kV H coins then
    f16CheckpointTableSZ (oracleSpec dc lc H) ((L.hF16 H).toF16 ContractAny borrow deref hGood)
  else fun _ _ => []

/-- Projected ledger events of `MasterLedgerNoG4Z` at world `H`.  On any `H` with a non-failing coin
sample, this equals `projectF16SeqSZ (oracleSpec dc lc H) ((L.hF16 H).toF16 …)`. -/
def MasterLedgerNoG4Z.events {D : LiteralByteProtocol.Decoder} {d : Input}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG4Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports)
    (H : Bytes → State) : List LedgerEvent :=
  projectTxSeq pool L.master L.masterBytes (L.ckTable ContractAny borrow deref H) (L.initTx H :: L.rest H)

def E2EFundsBadNativeNoG4Z (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG4Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  NativePayoutBad D d adv kV pool ts before after natives H coins ∨
  ∃ L ∈ masters, utxoConservationBad (L.events ContractAny borrow deref) L.extW H coins

/-- **End-to-end native funds headline with ZERO real-host premises AND G4 DISCHARGED.**

Every premise is at world `H` (`oracleSpec dc lc H`), `TerminalRootAppendSoundS` (G4) is eliminated
via the eighth/ninth-pass theorems plus the adopted row `carrierFaithfulAt` (10 Dec ~07:35 UTC) and
the adopted verifier borrow rows (`tryBorrowData`, `refDeref`), and acceptance of every committed
terminal call is derived from `hProc` (`RootCallIdentifiedAt` carries identification only).
Exact same conclusion and exact same bound `e2eBoundSlack Q Q_P K`. -/
theorem e2e_funds_theorem_native_porth2_noG4Z
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG4 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG4Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : ∃ H, QueryAccountAllS (oracleSpec dc lc H) Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeNoG4Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  -- 1. M-F1-5: per-master nullifier nodup at every world H (no G4 needed)
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup :=
    fun H => (rows H).nodup (ts H) (before H) (after H) (hSeq H)
      (fun t ht => (hClass H t ht).shared.toDS8 (rows H).systemId)
  have hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup := by
    intro L hL H
    obtain ⟨pre, hpre⟩ := hSuffix L hL H
    have h := hNodup H L.master
    rw [hpre] at h
    exact nodup_forMaster_suffix pool L.master pre _ h
  -- 2. M-F1-9: native vault solvency and containment in BadExtractV at every world H (no G4 needed)
  have hRt : ∀ nv ∈ natives, ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModelS (oracleSpec dc lc H) H pool nv.vaultKey nv.rentMin t
        (campaignRuns D d adv kV H) :=
    fun nv hnv H t ht => (hClass H t ht).toRuntime nv hnv
  have hNatDet : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    obtain ⟨_, _, hShape, hRent, _, _⟩ :=
      multiIx33_seq_exhaust_and_solvencyS (sp := oracleSpec dc lc H) H pool
        nv.vaultKey nv.rentMin (hNatRent nv hnv) (ts H) (campaignRuns D d adv kV H)
        (before H) (after H) (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H)
    exact ⟨hShape, hRent⟩
  have hNatCov : ∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    exact native_bad_imp_rustFailsS (sp := oracleSpec dc lc H) D d ContractAny pool
      nv.vaultKey nv.rentMin (hNatRent nv hnv) adv kV ts before after H coins
      (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hSeq H) (hRt nv hnv H) hB
  -- 3. M-F1-6 + M-F1-7 conservation on `¬ BadExtractV` (G4 proved at every H with `¬ BadExtractV H coins`)
  obtain ⟨H₀, hAcct₀⟩ := hAcct
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P kP Q_P_tot := hAcct₀.bound hChunks
  have hSub : ∀ H coins,
      E2EFundsBadNativeNoG4Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters H coins →
      (BadExtractV D d adv kV H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtractV D d adv kV H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNat | ⟨L, hL, hConsBad⟩
      · exact Or.inl (Or.inl (hNatCov H coins hNat))
      · have hGood : ∃ coins', ¬ BadExtractV D d adv kV H coins' := ⟨coins, hExt⟩
        let hF16H := (L.hF16 H).toF16 ContractAny borrow deref hGood
        have hEvEq : L.events ContractAny borrow deref H = projectF16SeqSZ (oracleSpec dc lc H) hF16H := by
          unfold MasterLedgerNoG4Z.events MasterLedgerNoG4Z.ckTable projectF16SeqSZ
          simp only [hGood, ↓reduceDIte]
          rfl
        have hSpendCoversL : SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV)
            (L.events ContractAny borrow deref) L.extW := by
          rw [hExtW L hL]
          exact spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
            (L.ckTable ContractAny borrow deref)
            (fun H' => L.initTx H' :: L.rest H')
            (L.events ContractAny borrow deref)
            (fun _ => rfl)
            (fun H' => (L.hF16 H').terminalRootsSubmitted)
        have hCovH := hSpendCoversL H coins hExt
        dsimp only [utxoConservationBad] at hConsBad
        rw [hEvEq] at hCovH hConsBad
        rcases pool_ledger_refinement_to_conservation_forMasterSZ (sp := oracleSpec dc lc H)
            hChunks (hF15 L hL H) hF16H (L.extW H coins) hCovH with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · rw [← hEvEq] at hColl
          exact Or.inl (Or.inr (hReduceColl L hL H coins hColl))
        · rw [← hEvEq] at hZero
          exact Or.inr (hReduceZero L hL H coins hZero)
  have h1 := campaignMass_mono (domV D d adv kV) g hSub
  have h2 := campaignMass_union_le (domV D d adv kV) g
    (fun H coins => BadExtractV D d adv kV H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le (domV D d adv kV) g
    (BadExtractV D d adv kV) (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass (domV D d adv kV) g (fun H coins => collFound (H, coins)) ≤
      epsP2Coll (Q_P + 8064 * kP) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass (domV D d adv kV) g (fun H coins => zeroPreFound (H, coins)) ≤
      epsZeroPreimage (Q_P + 8064 * kP) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  have hS := verifierCampaignSoundness_slack D d ContractAny ContractReserve adv kV Q budget g
  have hSK := epsSoundSlack_mono_k Q hkV hK
  have hP2K := epsP2Coll_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have hZPK := epsZeroPreimage_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  refine ⟨hNodup, hNatDet, ?_⟩
  unfold e2eBoundSlack
  linarith

/-! ## 8. Non-vacuity of `carrierFaithfulAt` and `#print axioms` -/

end AspisE2E.PortH.G4


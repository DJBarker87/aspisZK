import E2EPortHG4
import E2EPortHG2Writes

/-!
# E2EPortHG2 — G2 (`WriteLogInBounds32`) discharged from the adopted row `WriteOwnAccountBoundsRow`

Every Pool root's per-root `hBounds : WriteLogInBounds32 ...` (inside `PoolRootEntrypointF16S`, and `hInitBounds` of the
initialize root) is replaced by the adopted row `AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow` (owner, 11 Dec 2026), pinned
to the root's own accounts, entry state and forward-run log, plus the proved own-account-write theorem
`processTraceAt7_writes_own_accountS` (E2EPortHG2Writes).  The new headline
`e2e_funds_theorem_native_porth3_noG2` is a corollary of `e2e_funds_theorem_native_porth2_noG4` (conclusion and bound unchanged).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G2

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

open AspisE2E.PortH.G4

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- `PoolRootEntrypointF16S` with the open per-root field `hBounds : WriteLogInBounds32 ...` REPLACED by the
adopted row `WriteOwnAccountBoundsRow` (owner, 11 Dec 2026) pinned to the root's own accounts `infos`, its own
entry state `root.pre`, and the log of its own forward run `processTraceAt7S sp env pool infos data []`. -/
inductive PoolRootEntrypointNoG2 (sp : TerminalSpec)
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21) : Prop where
  | mk
      (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hProc : (processAt7V sp.host) env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : RuntimeFaithfulPool33S (sp := sp) env pool infos ix.data.slice u s v w lamportPost root)
      (hRow : ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
        AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow u s v w lamportPost infos root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root) :
      PoolRootEntrypointNoG2 (sp := sp) env pool cellBytes cellLamports u s v w lamportPost root

theorem PoolRootEntrypointNoG2.toF16 {sp : TerminalSpec} {env : InvocationSyscalls7}
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {root : Execution21}
    (h : PoolRootEntrypointNoG2 sp env pool cellBytes cellLamports u s v w lp root) :
    PoolRootEntrypointF16S sp env pool cellBytes cellLamports u s v w lp root := by
  cases h with
  | mk ix infos sg b a ok body hEq hProg hProc hFaith hRow hEO hED hEL =>
    exact .mk ix infos sg b a ok body hEq hProg hProc hFaith
      (fun log hTr => writeLogInBounds32_of_own_rowS (sp := sp) env pool infos ix.data.slice
        u s v w lp root.pre log hTr (hRow log hTr)) hEO hED hEL

/-- `RootClassE2ENoG4` with `PoolRootEntrypointNoG2` in place of `PoolRootEntrypointF16S`. -/
inductive RootClassE2ENoG2 (sp : TerminalSpec)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointNoG2 sp env pool cellBytes cellLamports u s v w lamportPost root)
      (hCreateVis : ∀ (ix : solana_instruction.Instruction)
        (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
        (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
        root = .call ix infos sg b a ok body →
        ∀ rent, env.rent = .ok (.Ok rent) →
        AspisSequenceInvariants.CarriedBorrow.TerminalCreationCopyVisible createExecute u s v w root.pre pool infos ix.data.slice rent ()) :
      RootClassE2ENoG2 sp pool cellBytes cellLamports createExecute u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZero : AspisE2E.ForestBase.ForeignZeroAssignAtom pool ix.program_id body)
      (hGate : NestedPoolGateS sp pool body) :
      RootClassE2ENoG2 sp pool cellBytes cellLamports createExecute u s v w lamportPost
        (.call ix infos sg b a ok body)

theorem RootClassE2ENoG2.toNoG4 {sp : TerminalSpec} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2ENoG2 sp pool cellBytes cellLamports createExecute u s v w lamportPost r) :
    RootClassE2ENoG4 sp pool cellBytes cellLamports createExecute u s v w lamportPost r := by
  cases h with
  | poolRoot env _ hSucc hEp hCV => exact .poolRoot env _ hSucc hEp.toF16 hCV
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

inductive TxClassSharedE2ENoG2 (sp : TerminalSpec)
    (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.after)
      (hRoots : ∀ r ∈ t.1.instructions,
        RootClassE2ENoG2 sp pool cellBytes cellLamports createExecute u s v w lamportPost r)
  | failed
      (hFailed : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1)

theorem TxClassSharedE2ENoG2.toNoG4 {sp : TerminalSpec} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassSharedE2ENoG2 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t) :
    TxClassSharedE2ENoG4 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t := by
  cases h with
  | committed hC hPre hTh hRoots => exact .committed hC hPre hTh (fun r hr => (hRoots r hr).toNoG4)
  | failed hF hRow => exact .failed hF hRow

structure TxClassE2ENoG2 (sp : TerminalSpec) (H : Bytes → State) (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (natives : List NativeVaultSpec)
    (runs : List (Submission Bytes State EntryContext Bool))
    (t : ObservedTransaction13) : Prop where
  shared : TxClassSharedE2ENoG2 sp pool sys cellBytes cellLamports createExecute u s v w lamportPost t
  native : ∀ nv ∈ natives, NativeVaultIxModelE2ES sp H pool nv.vaultKey nv.rentMin t runs

theorem TxClassE2ENoG2.toNoG4 {sp : TerminalSpec} {H : Bytes → State} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {natives : List NativeVaultSpec} {runs : List (Submission Bytes State EntryContext Bool)}
    {t : ObservedTransaction13}
    (h : TxClassE2ENoG2 sp H pool sys cellBytes cellLamports createExecute u s v w lamportPost natives runs t) :
    TxClassE2ENoG4 sp H pool sys cellBytes cellLamports createExecute u s v w lamportPost natives runs t :=
  ⟨h.shared.toNoG4, h.native⟩

/-- `RootClassF16PS` with `PoolRootEntrypointNoG2`. -/
inductive RootClassF16NoG2 (sp : TerminalSpec)
    (poolExtra : InvocationSyscalls7 → Execution21 → Prop)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointNoG2 (sp := sp) env pool cellBytes cellLamports u s v w lamportPost root)
      (hExtra : poolExtra env root) :
      RootClassF16NoG2 (sp := sp) poolExtra pool cellBytes cellLamports u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZero : AspisE2E.ForestBase.ForeignZeroAssignAtom pool ix.program_id body)
      (hGate : NestedPoolGateS (sp := sp) pool body) :
      RootClassF16NoG2 (sp := sp) poolExtra pool cellBytes cellLamports u s v w lamportPost (.call ix infos sg b a ok body)

theorem RootClassF16NoG2.toF16 {sp : TerminalSpec}
    {poolExtra : InvocationSyscalls7 → Execution21 → Prop}
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassF16NoG2 sp poolExtra pool cellBytes cellLamports u s v w lp r) :
    RootClassF16PS sp poolExtra pool cellBytes cellLamports u s v w lp r := by
  cases h with
  | poolRoot env _ hSucc hEp hExtra => exact .poolRoot env _ hSucc hEp.toF16 hExtra
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact .nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

inductive TxClassF16NoG2 (sp : TerminalSpec)
    (poolExtra : InvocationSyscalls7 → Execution21 → Prop)
    (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.after)
      (hRoots : ∀ r ∈ t.1.instructions,
        RootClassF16NoG2 (sp := sp) poolExtra pool cellBytes cellLamports u s v w lamportPost r)
  | failed
      (hFailed : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1)

theorem TxClassF16NoG2.toF16 {sp : TerminalSpec}
    {poolExtra : InvocationSyscalls7 → Execution21 → Prop}
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {u : InvocationPostState} {s : SignedInvocationPostState} {v : InvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassF16NoG2 sp poolExtra pool sys cellBytes cellLamports u s v w lp t) :
    TxClassF16PS sp poolExtra pool sys cellBytes cellLamports u s v w lp t := by
  cases h with
  | committed hC hPre hTh hRoots => exact .committed hC hPre hTh (fun r hr => (hRoots r hr).toF16)
  | failed hF hRow => exact .failed hF hRow

structure F16SequenceHypsNoG2 (dc : DataCells) (lc : LamportCells)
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
  hInitProc : processAt7V (oracleSpec dc lc H).host initEnv pool initInfos initIx.data.slice = .ok (.Ok ())
  hInitFaith : RuntimeFaithfulPool33S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice u s v w lamportPost initRoot
  hInitRow : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow u s v w lamportPost initInfos initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool u s v w initInfos initIx.data.slice rent () () log initRoot.pre
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16NoG2 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r')
      pool cellBytes cellLamports u s v w lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16NoG2 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r')
      pool system cellBytes cellLamports u s v w lamportPost t

/-- Conversion to the G4-discharged hypotheses: `hInitBounds` from the adopted row via
`writeLogInBounds32_of_own_rowS`; the tail and rest classes via `RootClassF16NoG2.toF16` / `TxClassF16NoG2.toF16`. -/
def F16SequenceHypsNoG2.toNoG4 {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG2 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
    F16SequenceHypsNoG4 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after where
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
  zeroAssign := h.zeroAssign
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
  hInitBounds := fun log hTr => by
    have hb := writeLogInBounds32_of_own_rowS (sp := oracleSpec dc lc H) h.initEnv pool h.initInfos
      h.initIx.data.slice h.u h.s h.v h.w h.lamportPost h.initRoot.pre log hTr (h.hInitRow log hTr)
    exact hb
  hInitMagic := h.hInitMagic
  hInitCopy := h.hInitCopy
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := fun r hr => (h.hInitTailRoots r hr).toF16
  hRestClass := fun t ht => (h.hRestClass t ht).toF16

/-- Per-master record with NO real-host premises, NO G4 premise and NO G2 premise (`WriteLogInBounds32`). -/
structure MasterLedgerNoG2 (D : LiteralByteProtocol.Decoder) (d : Input)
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
  hF16 : ∀ H, F16SequenceHypsNoG2 dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system master masterBytes cellBytes cellLamports
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

def MasterLedgerNoG2.toNoG4 {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG2 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports) :
    MasterLedgerNoG4 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports where
  master := L.master
  masterBytes := L.masterBytes
  initTx := L.initTx
  rest := L.rest
  before := L.before
  after := L.after
  hF16 := fun H => (L.hF16 H).toNoG4
  extW := L.extW

/-- The failure event of the G2-free headline: `E2EFundsBadNativeNoG4` over the `toNoG4` images of the masters
(same payout failure; per master, the conservation failure of the projected ledger events of the converted record). -/
def E2EFundsBadNativeNoG2 (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (masters : List (MasterLedgerNoG2 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  E2EFundsBadNativeNoG4 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
    pool token system cellBytes cellLamports ts before after natives
    (masters.map MasterLedgerNoG2.toNoG4) H coins

/-- Unfolded form of the failure event: the payout failure, or a conservation failure of one master's projected events. -/
theorem E2EFundsBadNativeNoG2_iff (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (masters : List (MasterLedgerNoG2 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    E2EFundsBadNativeNoG2 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports ts before after natives masters H coins ↔
    (NativePayoutBad D d adv kV pool ts before after natives H coins ∨
      ∃ L ∈ masters, utxoConservationBad (L.toNoG4.events ContractAny borrow deref) L.extW H coins) := by
  unfold E2EFundsBadNativeNoG2 E2EFundsBadNativeNoG4
  simp only [List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨L, hL, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨L, hL, h⟩
  · rintro (h | ⟨L, hL, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨L, hL, rfl⟩, h⟩

/-- **End-to-end native funds headline: ZERO real-host premises, G4 DISCHARGED, G2 DISCHARGED.**

Identical to `e2e_funds_theorem_native_porth2_noG4` except: (i) `hClass` uses `TxClassE2ENoG2` and each master uses
`F16SequenceHypsNoG2`, in which every Pool root's `WriteLogInBounds32` field is replaced by the adopted row
`WriteOwnAccountBoundsRow` (owner, 11 Dec 2026) for that root's own accounts, own entry state and own forward-run log
`processTraceAt7S (oracleSpec dc lc H) env pool infos data []`; (ii) the masters are the `NoG2` records, whose
conservation events are those of their `toNoG4` images.  Conclusion and bound `e2eBoundSlack Q Q_P K` unchanged. -/
theorem e2e_funds_theorem_native_porth3_noG2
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
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG2 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG2 D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG4.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : ∃ H, QueryAccountAllS (oracleSpec dc lc H) Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeNoG2 D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  have h := e2e_funds_theorem_native_porth2_noG4 dc lc D d ContractAny ContractReserve cellBytes1 refBytes
    borrow deref adv kV Q budget g pool token system cellBytes cellLamports hChunks rows ts before after hSeq
    natives (fun H t ht => (hClass H t ht).toNoG4) hNatRent hNatInit
    (masters.map MasterLedgerNoG2.toNoG4)
    (by
      intro L' hL' H
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
      exact hSuffix L hL H)
    (by
      intro L' hL'
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
      exact hExtW L hL)
    Q_P kP Q_P_tot hAcct collFound hP2Coll
    (by
      intro L' hL' H coins hc
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
      exact hReduceColl L hL H coins hc)
    zeroPreFound hZeroPre
    (by
      intro L' hL' H coins hc
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
      exact hReduceZero L hL H coins hc)
    K hkV hkP hK
  exact h

#print axioms E2EFundsBadNativeNoG2_iff
#print axioms writeLogInBounds32_of_own_rowS
#print axioms PoolRootEntrypointNoG2.toF16
#print axioms F16SequenceHypsNoG2.toNoG4
#print axioms e2e_funds_theorem_native_porth3_noG2

end AspisE2E.PortH.G2
end

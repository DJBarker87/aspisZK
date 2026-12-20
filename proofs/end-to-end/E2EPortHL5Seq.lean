import E2EPortHM2Z9
import E2EPortHL5Faith

/-! The porth6 master sequence retains the joined post-state functions.
Three proposed rows remain explicit. Entry facts are consequences of the shared class
and suffix premises, as proved below. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G3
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

open AspisE2E.PortH.G4 AspisE2E.PortH.G2

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.PortH.L5
structure F16SequenceHyps6 (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (H : Bytes → State) (runs : List (Submission Bytes State EntryContext Bool))
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState) : Type where
  hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes
  boxFromVec : BoxArrayFromVec8 Lane12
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
  hInitFaith : RuntimeFaithfulPool33S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initRoot
  hInitRow : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost initInfos initRoot.pre log
  hInitZ32 : ∀ log, processTraceAt7S (oracleSpec dc lc H) initEnv pool initInfos initIx.data.slice [] = .ok (.Ok (), log) →
    ZeroAssignCpiLog32 pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initRoot.pre log
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hEntryOwner : EntryOwner8 initInfos initRoot.pre
  hEntryData : AspisContracts.EntryData cellBytes initInfos initRoot
  hUnseeded : UnseededWritableRow
  hCopyOA : CopyOwnerAndAccountFrame rows.signed
  hEmpty : DataIsEmptyLink cellBytes initInfos
  hInitSystem : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    SystemCreationLog system rows.unsigned rows.signed rows.verifier rows.writePost initRoot.pre log ∧
    AssignSetsOwnerRow system rows.unsigned rows.signed rows.verifier rows.writePost initRoot.pre log ∧
    TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost initRoot.pre log ∧
    AllocatePreservesOwnerRow system rows.unsigned rows.signed rows.verifier rows.writePost initRoot.pre log
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master
  hInitTailRoots : ∀ r ∈ initTail,
    RootClassF16NoG3 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r')
      pool cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r
  hRestClass : ∀ t ∈ rest,
    TxClassF16NoG3 (oracleSpec dc lc H)
      (fun env r' => RootCarrierFaithful dc lc cellBytes1 cellBytes H env pool r' ∧
        RootCallIdentifiedAt dc lc H runs env pool r' ∧
        ZRowS (oracleSpec dc lc H) pool rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env r')
      pool system cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t

def F16SequenceHyps6.toPorth5 {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHyps6 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after) :
    F16SequenceHypsNoG3Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after where
  hMasterBytes := h.hMasterBytes
  boxFromVec := h.boxFromVec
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
  hInitRow := h.hInitRow
  hInitZ32 := h.hInitZ32
  hInitMagic := h.hInitMagic
  hInitCopy := by
    intro rent log hRent hSrc
    obtain ⟨rent', log', hr, ht, _, _, hz, hok⟩ := initialize_of_entrypoint_magicSZ
      (sp := oracleSpec dc lc H) h.initEnv pool rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost h.initRoot h.initIx h.initInfos h.hInitProc h.hInitFaith
      (fun l hl => writeLogInBounds32_of_own_rowS (sp := oracleSpec dc lc H) h.initEnv pool h.initInfos
        h.initIx.data.slice rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        h.initRoot.pre l hl (h.hInitRow l hl)) h.hInitZ32 h.hInitMagic
    have he := core.result.Result.Ok.inj (Result.ok_injective (hr.symm.trans hRent))
    subst rent'
    have he' := (Prod.mk.inj (Result.ok_injective (ht.symm.trans hSrc))).2
    subst log'
    obtain ⟨hs, ha, ht, hal⟩ := h.hInitSystem rent log hRent hSrc
    exact init_copy_of_rows rows h.hEntryOwner h.hEntryData h.hEmpty h.hCopyOA h.hUnseeded
      hz hok hs ha ht hal
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := h.hInitTailRoots
  hRestClass := h.hRestClass

/-- The porth5 class for the committed initialization provides both entry facts. -/
theorem entry_of_class {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG3Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after)
    (hc : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initTx) :
    EntryOwner8 h.initInfos h.initRoot.pre ∧ AspisContracts.EntryData cellBytes h.initInfos h.initRoot := by
  cases hc with
  | failed hf _ => exact False.elim (by have he := h.hInitCommitted; rw [hf] at he; contradiction)
  | committed _ _ _ hr =>
    have hroot := hr h.initRoot (by rw [h.hInitInsts]; exact List.mem_cons_self ..)
    rw [h.hInitEq] at hroot ⊢
    cases hroot with
    | nonPoolRoot _ _ _ _ _ _ _ hn => exact False.elim (hn h.hInitProg)
    | poolRoot env _ _ hep _ =>
      cases hep with
      | mk _ _ _ _ _ _ _ he _ _ _ _ ho hd _ =>
        cases he
        exact ⟨ho, hd⟩

/-- Construct the new record from a porth5 sequence, shared class, and independent SDK
and System facts. No implication from the old endpoint alone is claimed. -/
def F16SequenceHypsNoG3Z.withInitRows {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG3Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after)
    (hc : TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initTx)
    (hun : UnseededWritableRow) (hframe : CopyOwnerAndAccountFrame rows.signed)
    (hem : DataIsEmptyLink cellBytes h.initInfos)
    (hs : ∀ rent log,
      h.initEnv.rent = .ok (.Ok rent) →
      initializeTrace solana pool h.initInfos h.initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
      SystemCreationLog system rows.unsigned rows.signed rows.verifier rows.writePost h.initRoot.pre log ∧
      AssignSetsOwnerRow system rows.unsigned rows.signed rows.verifier rows.writePost h.initRoot.pre log ∧
      TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost h.initRoot.pre log ∧
      AllocatePreservesOwnerRow system rows.unsigned rows.signed rows.verifier rows.writePost h.initRoot.pre log) :
    F16SequenceHyps6 dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after where
  hMasterBytes := h.hMasterBytes
  boxFromVec := h.boxFromVec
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
  hInitRow := h.hInitRow
  hInitZ32 := h.hInitZ32
  hInitMagic := h.hInitMagic
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := h.hInitTailRoots
  hRestClass := h.hRestClass
  hEntryOwner := (entry_of_class h hc).1
  hEntryData := (entry_of_class h hc).2
  hUnseeded := hun
  hCopyOA := hframe
  hEmpty := hem
  hInitSystem := hs

#print axioms F16SequenceHyps6.toPorth5
#print axioms F16SequenceHypsNoG3Z.withInitRows
end AspisE2E.PortH.G3

import E2EPortHM2Z8
import E2EPortHG3

/-!
# E2EPortHM2Z9: `E2EPortHG3`: `F16SequenceHypsNoG3Z`, `MasterLedgerNoG3Z` and the headline `e2e_funds_theorem_native_porth5` without `zeroAssign`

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

/-- `F16SequenceHypsNoG2Z` with the post-state join: the campaign's rows `rows` are a PARAMETER; the master record no
longer carries its own `u s v w lamportPost`, the SDK rows, the frames and the boundaries, they are the fields of
`rows`.  Fields that are not in `rows` stay.  The CPI half of G3 (`zeroAssign`) and G5 (`hInitCopy`) are retained
and now speak about `rows.unsigned`, `rows.signed`, `rows.verifier`, `rows.writePost`. -/
structure F16SequenceHypsNoG3Z (dc : DataCells) (lc : LamportCells)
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
  hInitCopy : ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    InitializeCreatedCopyFaithful pool rows.unsigned rows.signed rows.verifier rows.writePost initInfos
      initIx.data.slice rent () () log initRoot.pre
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

/-- Conversion to the G2 hypotheses: every field that the join removed is `rows`'s field; the verifier invocation is
the campaign's `verifierInvocation rows.VerifierAccepts rows.response`. -/
def F16SequenceHypsNoG3Z.toNoG2 {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (h : F16SequenceHypsNoG3Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports rows initTx rest before after) :
    F16SequenceHypsNoG2Z dc lc cellBytes1 H runs
      pool token system master masterBytes cellBytes cellLamports initTx rest before after where
  hMasterBytes := h.hMasterBytes
  eqRow := rows.eqRow
  bytesRow := rows.bytesRow
  boxFromVec := h.boxFromVec
  clone := rows.clone
  metas := rows.metas
  createExecute := rows.createExecute
  createBoundary := rows.createBoundary
  createMeta := rows.createMeta
  allocateMeta := rows.allocateMeta
  assignMeta := rows.assignMeta
  transferMeta := rows.transferMeta
  invoke := verifierInvocation rows.VerifierAccepts rows.response
  verifierBoundary := rows.verifierBoundary
  carried := rows.hBorrowCarried
  lamportsCarried := rows.hLamportsCarried
  builders := rows.builders
  systemId := rows.systemId
  tokenId := rows.tokenId
  hPoolNeSys := rows.hPoolNeSys
  hPoolNeTok := rows.hPoolNeTok
  u := rows.unsigned
  s := rows.signed
  v := rows.verifier
  w := rows.writePost
  lamportPost := rows.lamportPost
  ownerRow := rows.ownerRow
  unsignedFrame := rows.unsignedFrame
  signedFrame := rows.signedFrame
  createFrame := rows.createFrame
  verifierFrame := rows.verifierFrame
  writeData := rows.writeBoundary
  writeFrame := rows.writeFrame
  lamportBoundary := rows.lamportBoundary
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
  hInitCopy := h.hInitCopy
  hInitMasterKey := h.hInitMasterKey
  hInitTailRoots := fun r hr => (h.hInitTailRoots r hr).toNoG2
  hRestClass := fun t ht => (h.hRestClass t ht).toNoG2

/-- Per-master record with the post-state join: its sequence hypotheses are over the campaign's rows `rows`. -/
structure MasterLedgerNoG3Z (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : (Bytes → State) → ObservedTransaction13
  rest : (Bytes → State) → List ObservedTransaction13
  before : (Bytes → State) → PhysicalAccountState
  after : (Bytes → State) → PhysicalAccountState
  hF16 : ∀ H, F16SequenceHypsNoG3Z dc lc cellBytes1 H (campaignRunsV D d adv kV H)
    pool token system master masterBytes cellBytes cellLamports (rows H)
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

def MasterLedgerNoG3Z.toNoG2 {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}
    (L : MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows) :
    MasterLedgerNoG2Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports where
  master := L.master
  masterBytes := L.masterBytes
  initTx := L.initTx
  rest := L.rest
  before := L.before
  after := L.after
  hF16 := fun H => (L.hF16 H).toNoG2
  extW := L.extW

/-- The failure event of the join headline: `E2EFundsBadNativeNoG2Z` over the `toNoG2` images of the masters. -/
def E2EFundsBadNativeNoG3Z (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  E2EFundsBadNativeNoG2Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
    pool token system cellBytes cellLamports ts before after natives
    (masters.map MasterLedgerNoG3Z.toNoG2) H coins

theorem E2EFundsBadNativeNoG3_iffZ (D : LiteralByteProtocol.Decoder) (d : Input)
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
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system cellBytes cellLamports rows ts before after natives masters H coins ↔
    (NativePayoutBad D d adv kV pool ts before after natives H coins ∨
      ∃ L ∈ masters, utxoConservationBad
        (L.toNoG2.toNoG4.events ContractAny borrow deref) L.extW H coins) := by
  unfold E2EFundsBadNativeNoG3Z
  rw [E2EFundsBadNativeNoG2_iffZ]
  simp only [List.mem_map]
  constructor
  · rintro (h | ⟨L', ⟨L, hL, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨L, hL, h⟩
  · rintro (h | ⟨L, hL, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨L.toNoG2, ⟨L, hL, rfl⟩, h⟩

/-- **End-to-end native funds headline `porth4`: zero real-host premises, G4, G2 DISCHARGED, G3 atom half
DISCHARGED from the adopted row, post-state join PROVED by construction.**

Identical to `e2e_funds_theorem_native_porth3_noG2Z` except: (i) `hClass` uses `TxClassE2ENoG3`: the `hZero :
ForeignZeroAssignAtom` field of every non-Pool root is replaced by the adopted row `ZeroAssignAtomRow` (owner,
11 Dec 2026) for that root's own tree; (ii) the masters are `MasterLedgerNoG3Z` records over the SAME rows
`rows : ∀ H, DoubleSpendRowsE2ES …` that `hClass` uses, so the master's `u s v w lamportPost`, SDK rows, frames and
boundaries ARE `(rows H).unsigned`, `(rows H).signed`, `(rows H).verifier`, `(rows H).writePost`,
`(rows H).lamportPost`, … (no free copies).  RETAINED: the CPI half of G3 (`zeroAssign`) and G5 (`hInitCopy`).
Conclusion and bound `e2eBoundSlack Q Q_P K` unchanged. -/
theorem e2e_funds_theorem_native_porth5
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
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2ENoG3 (oracleSpec dc lc H) H pool system cellBytes cellLamports
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost natives (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : ∃ H, QueryAccountAllS (oracleSpec dc lc H) Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.toNoG2.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.toNoG2.toNoG4.events ContractAny borrow deref H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system cellBytes cellLamports rows ts before after natives masters) ≤
      e2eBoundSlack Q Q_P K := by
  have h := e2e_funds_theorem_native_porth3_noG2Z dc lc D d ContractAny ContractReserve cellBytes1 refBytes
    borrow deref adv kV Q budget g pool token system cellBytes cellLamports hChunks rows ts before after hSeq
    natives (fun H t ht => (hClass H t ht).toNoG2) hNatRent hNatInit
    (masters.map MasterLedgerNoG3Z.toNoG2)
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


end AspisE2E.PortH.G3


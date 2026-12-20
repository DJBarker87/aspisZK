import E2EHarvestIndexedInit
import E2EHarvestRoots
import E2EPortHL5NightVaultCommit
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

open AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
variable {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

structure SourceStart (dc : DataCells) (lc : LamportCells)
    (H : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports)
    (initTx : ObservedTransaction13) : Type where
  hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes
  boxFromVec : BoxArrayFromVec8 Lane12
  hClean : PreInitClean pool masterBytes initTx.1.before
  initRoot : Execution21
  initTail : List Execution21
  hInitCommitted : initTx.1.committed = true
  hInitInsts : initTx.1.instructions = initRoot :: initTail
  initIx : solana_instruction.Instruction
  initInfos : Slice solana_account_info.AccountInfo
  initSg : List solana_pubkey.Pubkey
  initB : PhysicalAccountState
  initA : PhysicalAccountState
  initOk : Bool
  initBody : Execution21
  hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody
  hInitProg : initIx.program_id = pool
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitBody : ∀ initEnv,
    PoolRootEntrypointNoG2 (oracleSpec dc lc H) initEnv pool cellBytes cellLamports rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost initRoot → ∀ rent log,
    initEnv.rent = .ok (.Ok rent) →
    initializeTrace solana pool initInfos initIx.data.slice rent () [] = .ok ((.Ok (), ()), log) →
    indexedBodyRows rows.unsigned rows.signed initRoot.pre initBody log
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master

theorem source_sequence {initTx : ObservedTransaction13} {rest pre : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (start : SourceStart dc lc H pool token system master masterBytes cellBytes cellLamports rows initTx)
    (seq : Transactions13 (pre ++ initTx :: rest) before after)
    (identify : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env, RootCallIdentifiedAt dc lc H runs env pool r)
    (shared : ∀ t ∈ initTx :: rest, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cellBytes cellLamports
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (facts : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 rows r) :
    Nonempty (F16SequenceHypsNoG3Z dc lc cellBytes1 H runs pool token system master masterBytes
      cellBytes cellLamports rows initTx rest initTx.1.before after) := by
  have tail := (AspisE2E.PortH.L5.Sat.transactions_at_split pre seq).2
  have first := shared initTx (List.mem_cons_self ..)
  have fc := facts initTx (List.mem_cons_self ..) start.hInitCommitted
  cases first with
  | failed hf _ => exact False.elim (by have h := start.hInitCommitted; rw [hf] at h; contradiction)
  | committed hc pp th roots =>
    have mem : start.initRoot ∈ initTx.1.instructions := by
      rw [start.hInitInsts]
      exact List.mem_cons_self ..
    have ic := identify initTx (List.mem_cons_self ..) hc
    have root := frame_root (ic _ mem) (roots _ mem) (fc _ mem)
    have tailRoots := fun r (hr : r ∈ start.initTail) => by
      have hm : r ∈ initTx.1.instructions := by rw [start.hInitInsts]; exact List.mem_cons_of_mem _ hr
      exact frame_root (ic _ hm) (roots _ hm) (fc _ hm)
    have others := fun t (ht : t ∈ rest) =>
      frame_tx (identify _ (List.mem_cons_of_mem _ ht)) (shared _ (List.mem_cons_of_mem _ ht)) (facts _ (List.mem_cons_of_mem _ ht))
    rw [start.hInitEq] at root
    cases root with
    | nonPoolRoot _ _ _ _ _ _ _ hn => exact False.elim (hn start.hInitProg)
    | poolRoot env _ succ entry extra =>
      have observed := start.hInitBody env (by rw [start.hInitEq]; exact entry)
      obtain ⟨_, _, zero⟩ := extra
      cases entry with
      | mk _ _ _ _ _ _ _ he prog proc faith row owner data _ =>
        cases he
        refine ⟨⟨start.hMasterBytes, start.boxFromVec, ⟨rfl, tail⟩, start.hClean,
          start.initRoot, start.initTail, hc, pp, start.hInitInsts, th, env,
          start.initIx, start.initInfos, start.initSg, start.initB, start.initA, start.initOk,
          start.initBody, start.hInitEq, start.hInitProg, ?_, proc, ?_, ?_, ?_, start.hInitMagic,
          ?_, start.hInitMasterKey,
          tailRoots, others⟩⟩
        · rw [start.hInitEq]; exact succ
        · rw [start.hInitEq]; exact faith
        · rw [start.hInitEq]; exact row
        · rw [start.hInitEq]; exact zero _ _ _ _ _ _ _ rfl prog
        · rw [start.hInitEq] at observed ⊢
          intro rent log hRent hSrc
          obtain ⟨rent', log', hr, ht, _, _, hz, hok⟩ := initialize_of_entrypoint_magicSZ
            (sp := oracleSpec dc lc H) env pool rows.unsigned rows.signed rows.verifier rows.writePost
            rows.lamportPost _ start.initIx start.initInfos proc faith
            (fun l hl => writeLogInBounds32_of_own_rowS (sp := oracleSpec dc lc H) env pool start.initInfos
              start.initIx.data.slice rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
              _ l hl (row l hl)) (zero _ _ _ _ _ _ _ rfl prog) start.hInitMagic
          have he := core.result.Result.Ok.inj (Result.ok_injective (hr.symm.trans hRent))
          subst rent'
          have he' := (Prod.mk.inj (Result.ok_injective (ht.symm.trans hSrc))).2
          subst log'
          exact init_copy_from_indexed_readback rows owner data hz hok
            (indexed_readback_of_body rows (observed rent log hRent hSrc))

#print axioms source_sequence
end AspisE2E.PortH.G3

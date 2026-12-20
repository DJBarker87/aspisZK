import E2EHarvestPathTrace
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
open AspisE2E.PortH.RuntimeNP

open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ProjectedDeposits
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.HarvestTransport (campaignProgram path_search point)
open AspisE2E.HarvestCache (found runP committedRoots)
attribute [local instance] Classical.propDecidable
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

open AspisE2E.PortH.G3.Reached (PathLedger)
local notation "Ledger" => PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (pathWideProgram path_wide_transfer path_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.HarvestTransport (pathBareMaster)
namespace Reached
open AspisE2E.F16BoundCorollary.PortS (answer_ok)
theorem ledger_member {H : Bytes → State} {ts : List ObservedTransaction13}
    (L : Ledger H) (suffix : ∃ pre, ts = pre ++ L.initTx :: L.rest) :
    (L.master,L.masterBytes) ∈ roster pool ts := by
  obtain ⟨pre,rfl⟩ := suffix
  obtain ⟨a,read,key⟩ := L.hF16.hInitMasterKey
  refine List.mem_filterMap.mpr ⟨L.initTx,List.mem_append_right _ List.mem_cons_self,?_⟩
  simp only [initID,L.hF16.hInitCommitted,ite_true,L.hF16.hInitInsts,L.hF16.hInitEq,
    L.hF16.hInitProg,L.hF16.hInitMagic,and_self,read,answer_ok,key,L.hF16.hMasterBytes,
    Option.map_some]

theorem realize {H : Bytes → State} {ts : List ObservedTransaction13}
    (ids : List MasterID)
    (available : ∀ u ∈ ids, ∃ L : Ledger H, (L.master,L.masterBytes) = u ∧
      ∃ pre, ts = pre ++ L.initTx :: L.rest) :
    ∃ masters : List (Ledger H), pathIDs masters = ids ∧
      ∀ L ∈ masters, ∃ pre, ts = pre ++ L.initTx :: L.rest := by
  induction ids with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons u us ih =>
    obtain ⟨L,rfl,h⟩ := available u List.mem_cons_self
    obtain ⟨ls,eq,tail⟩ := ih (fun v hv => available v (List.mem_cons_of_mem _ hv))
    refine ⟨L::ls,congrArg (List.cons _) eq,?_⟩
    intro R hr
    rcases List.mem_cons.mp hr with rfl|mem
    · exact h
    · exact tail R mem

theorem dynamic_cover
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (sample : CampaignSample) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    {row : DoubleSpendRowsE2ES (oracleSpec dc lc sample.1) pool token system cellBytes cellLamports}
    {before after : PhysicalAccountState}
    (seq : Transactions13 (ts sample.1) before after)
    (shared : ∀ t ∈ ts sample.1, TxClassSharedE2ENoG3 (oracleSpec dc lc sample.1) pool system cellBytes cellLamports
      row.createExecute row.unsigned row.signed row.verifier row.writePost row.lamportPost t)
    (facts : ∀ t ∈ ts sample.1, t.1.committed = true → ∀ r ∈ t.1.instructions, frameFacts cellBytes1 row r)
    (identify : ∀ t ∈ ts sample.1, t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env,
      RootCallIdentifiedAt dc lc sample.1 (campaignRunsV D d adv kV sample.1) env pool r)
    (starts : ∀ u ∈ roster pool (ts sample.1), ∃ pre t tail, ts sample.1 = pre ++ t :: tail ∧
      Nonempty (SourceStart dc lc sample.1 pool token system u.1 u.2 cellBytes cellLamports row t))
    (good : ¬ BadExtractV D d adv kV sample.1 sample.2) :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool (roster pool (ts sample.1)) ts spent
    ∀ L : Ledger sample.1, (∃ pre, ts sample.1 = pre ++ L.initTx :: L.rest) →
      utxoConservationBad (L.events ContractAny borrow deref)
        (extWOf D d adv kV (L.events ContractAny borrow deref)) sample.1 sample.2 →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample := by
  intro run L suffix bad
  have available : ∀ u ∈ roster pool (ts sample.1), ∃ R : Ledger sample.1, (R.master,R.masterBytes) = u ∧
      ∃ pre, ts sample.1 = pre ++ R.initTx :: R.rest := by
    intro u hu
    obtain ⟨pre,t,tail,eq,⟨start⟩⟩ := starts u hu
    have whole := seq
    rw [eq] at whole
    have back : ∀ r ∈ t :: tail, r ∈ ts sample.1 := by
      intro r hr
      rw [eq]
      exact List.mem_append_right _ hr
    obtain ⟨h⟩ := source_sequence start whole (fun r hr => identify r (back r hr))
      (fun r hr => shared r (back r hr)) (fun r hr => facts r (back r hr))
    exact ⟨⟨u.1,u.2,t,tail,t.1.before,after,h.toNoG2.toNoG4⟩,rfl,pre,eq⟩
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (ledger_member L suffix)
  obtain ⟨left,el,sl⟩ := realize (D:=D) (d:=d) (adv:=adv) (kV:=kV) (H:=sample.1)
    (dc:=dc) (lc:=lc) (cellBytes1:=cellBytes1) (pool:=pool) (token:=token) (system:=system)
    (cellBytes:=cellBytes) (cellLamports:=cellLamports) (ts:=ts sample.1) xs
    (fun u hu => available u (eq.symm ▸ List.mem_append_left _ hu))
  obtain ⟨right,er,sr⟩ := realize (D:=D) (d:=d) (adv:=adv) (kV:=kV) (H:=sample.1)
    (dc:=dc) (lc:=lc) (cellBytes1:=cellBytes1) (pool:=pool) (token:=token) (system:=system)
    (cellBytes:=cellBytes) (cellLamports:=cellLamports) (ts:=ts sample.1) ys
    (fun u hu => available u (eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
  have same : pathIDs (left ++ L::right) = roster pool (ts sample.1) := by
    rw [eq,← el,← er]
    exact List.map_append
  have all : ∀ R ∈ left ++ L::right, ∃ pre, ts sample.1 = pre ++ R.initTx :: R.rest := by
    intro R hr
    rcases List.mem_append.mp hr with m | m
    · exact sl R m
    rcases List.mem_cons.mp m with rfl | m
    · exact suffix
    · exact sr R m
  have hit := path_trace_cover ContractAny borrow deref hChunks sample (left ++ L::right)
    ts spent Q Q_P K budget spentBound rootBound hkV nd all good L
    (List.mem_append_right _ List.mem_cons_self) bad
  rw [same] at hit
  exact hit

#print axioms ledger_member
#print axioms realize
#print axioms dynamic_cover
end Reached
end AspisE2E.PortH.G3

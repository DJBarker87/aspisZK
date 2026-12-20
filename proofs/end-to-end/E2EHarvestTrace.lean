import E2EHarvestSweep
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
open AspisE2E.HarvestTransport (campaignProgram campaign_search point)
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

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (wideProgram wide_transfer campaign_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation


open AspisE2E.HarvestTransport (bareBatch bareMaster)
open AspisE2E.HarvestCache (bareSuffix visit witnessProg every)

abbrev MasterID := solana_pubkey.Pubkey × Array U8 32#usize

def staticIDs (masters : List Ledger) : List MasterID :=
  masters.map fun L => (L.master, L.masterBytes)

def fromTrace (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (id : MasterID) : MasterProjection :=
  let tail := laneSuffix pool id.2 ts
  ⟨id.1, id.2, ts.length - tail.length, tail, fun _ _ => []⟩

def traceMaster (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (m : solana_pubkey.Pubkey) : HarvestCache.Prog Unit :=
  match ids.find? (fun id => decide (id.1 = m)) with
  | none => .done ()
  | some id => bareSuffix pool id.1 id.2 (laneSuffix pool id.2 ts)

def traceProgram (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (cache : RecoveryCache) :=
  finder (AspisV8R19.OracleProgramOps.bind (visit witnessProg (every cache)) fun _ =>
    bareBatch (traceMaster pool ids ts) (ids.map Prod.fst).dedup)

def traceDeposits (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) :=
  productionDeposits pool ts (ids.map (fromTrace pool ts))

def Located (masters : List Ledger) (H : Bytes → State) (ts : List ObservedTransaction13) :=
  ∀ L ∈ masters, laneSuffix pool L.masterBytes ts = L.initTx H :: L.rest H

theorem locate
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (H : Bytes → State) (ts : List ObservedTransaction13)
    (suffix : ∀ L ∈ masters, ∃ pre, ts = pre ++ (L.initTx H :: L.rest H))
    (good : ∃ c, ¬ BadExtractV D d adv kV H c) : Located masters H ts := by
  intro L hl
  let h := (L.toNoG2.toNoG4.hF16 H).toF16 ContractAny borrow deref good
  obtain ⟨pre, rfl⟩ := suffix L hl
  have seq := h.hSeq
  rw [Transactions13] at seq
  apply laneSuffix_exact h.eqRow
  · change PreInitClean pool L.masterBytes (L.toNoG2.toNoG4.initTx H).1.before
    rw [seq.1]
    exact h.hClean
  · intro t ht
    exact ((checkpoint_tree_sequence_invariant_boundSZ_lane_history h).1 t ht).2

theorem trace_master_exact (masters : List Ledger) (H : Bytes → State)
    (ts : List ObservedTransaction13) (loc : Located masters H ts) :
    traceMaster pool (staticIDs masters) ts =
      bareMaster (masters.map fun L => L.toNoG2.toNoG4) H := by
  funext m
  induction masters with
  | nil => rfl
  | cons L rest ih =>
    have proj : L.toNoG2.toNoG4.master = L.master := rfl
    by_cases key : L.master = m
    · have eq := loc L List.mem_cons_self
      simp [traceMaster, staticIDs, bareMaster, proj, key, eq]
      rfl
    · have h := ih (fun R hr => loc R (List.mem_cons_of_mem _ hr))
      simpa [traceMaster, staticIDs, bareMaster, proj, key] using h

theorem trace_program_exact (masters : List Ledger) (H : Bytes → State)
    (ts : List ObservedTransaction13) (loc : Located masters H ts) (cache : RecoveryCache) :
    traceProgram pool (staticIDs masters) ts cache =
      wideProgram (masters.map fun L => L.toNoG2.toNoG4) H cache := by
  unfold traceProgram wideProgram
  rw [trace_master_exact masters H ts loc]
  simp only [staticIDs, List.map_map, Function.comp_def]
  rfl

theorem snapshots_ignored (pool : solana_pubkey.Pubkey) (v : MasterProjection) :
    taggedProjection pool {v with snapshots := fun _ _ => []} = taggedProjection pool v := by
  unfold taggedProjection
  congr 1

theorem trace_deposits_exact
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (H : Bytes → State) (ts : List ObservedTransaction13)
    (loc : Located masters H ts) :
    traceDeposits pool (staticIDs masters) ts =
      productionDeposits pool ts (masters.map fun L => actualMasterProjection ContractAny borrow deref
        L.toNoG2.toNoG4 ts H) := by
  simp only [traceDeposits, staticIDs, productionDeposits, productionTags, List.map_map,
    List.flatMap_map, Function.comp_def]
  congr 3
  funext x
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro L hl
  simp only [fromTrace, loc L hl]
  exact snapshots_ignored pool (actualMasterProjection ContractAny borrow deref L.toNoG2.toNoG4 ts H)

#print axioms locate
#print axioms trace_program_exact
#print axioms trace_deposits_exact
end AspisE2E.PortH.G3

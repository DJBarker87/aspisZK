import E2EHarvestPathSweep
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
def pathIDs {H : Bytes → State} (masters : List (Ledger H)) : List MasterID :=
  masters.map fun L => (L.master, L.masterBytes)

def PathLocated (H : Bytes → State) (masters : List (Ledger H)) (ts : List ObservedTransaction13) :=
  ∀ L ∈ masters, laneSuffix pool L.masterBytes ts = L.initTx :: L.rest

theorem path_locate
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (H : Bytes → State) (masters : List (Ledger H)) (ts : List ObservedTransaction13)
    (suffix : ∀ L ∈ masters, ∃ pre, ts = pre ++ (L.initTx :: L.rest))
    (good : ∃ c, ¬ BadExtractV D d adv kV H c) : PathLocated H masters ts := by
  intro L hl
  let h := (L.hF16).toF16 ContractAny borrow deref good
  obtain ⟨pre, rfl⟩ := suffix L hl
  have seq := h.hSeq
  rw [Transactions13] at seq
  apply laneSuffix_exact h.eqRow
  · change PreInitClean pool L.masterBytes (L.initTx).1.before
    rw [seq.1]
    exact h.hClean
  · intro t ht
    exact ((checkpoint_tree_sequence_invariant_boundSZ_lane_history h).1 t ht).2

theorem path_master_exact (H : Bytes → State) (masters : List (Ledger H))
    (ts : List ObservedTransaction13) (loc : PathLocated H masters ts) :
    traceMaster pool (pathIDs masters) ts =
      pathBareMaster H masters := by
  funext m
  induction masters with
  | nil => rfl
  | cons L rest ih =>
    by_cases key : L.master = m
    · have eq := loc L List.mem_cons_self
      simp [traceMaster, pathIDs, pathBareMaster, key, eq]
    · have h := ih (fun R hr => loc R (List.mem_cons_of_mem _ hr))
      simpa [traceMaster, pathIDs, pathBareMaster, key] using h

theorem path_program_exact (H : Bytes → State) (masters : List (Ledger H))
    (ts : List ObservedTransaction13) (loc : PathLocated H masters ts) (cache : RecoveryCache) :
    traceProgram pool (pathIDs masters) ts cache =
      pathWideProgram H masters cache := by
  unfold traceProgram pathWideProgram
  rw [path_master_exact H masters ts loc]
  simp only [pathIDs, List.map_map, Function.comp_def]

theorem path_deposits_exact
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (H : Bytes → State) (masters : List (Ledger H)) (ts : List ObservedTransaction13)
    (loc : PathLocated H masters ts) :
    traceDeposits pool (pathIDs masters) ts =
      productionDeposits pool ts (masters.map fun L => pathProjection ContractAny borrow deref
        L ts) := by
  simp only [traceDeposits, pathIDs, productionDeposits, productionTags, List.map_map,
    List.flatMap_map, Function.comp_def]
  congr 3
  funext x
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro L hl
  simp only [fromTrace, loc L hl]
  exact snapshots_ignored pool (pathProjection ContractAny borrow deref L ts)

#print axioms path_locate
#print axioms path_program_exact
#print axioms path_deposits_exact
theorem path_run_exact (allowance : Nat) (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (s : CampaignSample) (masters : List (Ledger s.1)) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (loc : PathLocated s.1 masters (ts s.1)) :
    traceRun D d adv kV allowance pool (pathIDs masters) ts
      (fun H => own H + poolCharge (oracleSpec dc lc H) (poolRows (steps H))) s =
      pathRun allowance contract borrow deref s masters ts steps own := by
  have result : ∀ hits charge cache,
      traceResult allowance hits charge pool (pathIDs masters) (ts s.1) cache =
      pathResult allowance hits charge s.1 masters cache := by
    intro hits charge cache
    unfold traceResult pathResult
    rw [path_program_exact s.1 masters _ loc]
  simp only [traceRun, traceFinder, path_deposits_exact contract borrow deref s.1 masters _ loc,
    trace_source_exact, result, pathRun]

#print axioms path_run_exact
theorem path_trace_cover
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (sample : CampaignSample) (masters : List (Ledger sample.1)) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    (suffix : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx :: L.rest))
    (good : ¬ BadExtractV D d adv kV sample.1 sample.2) :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool (pathIDs masters) ts spent
    ∀ L ∈ masters, utxoConservationBad (L.events ContractAny borrow deref)
      (extWOf D d adv kV (L.events ContractAny borrow deref)) sample.1 sample.2 →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample := by
  let empty : ∀ H, PoolSteps (oracleSpec dc lc H) Unit := fun _ => []
  have path_located := path_locate ContractAny borrow deref sample.1 masters (ts sample.1) suffix ⟨_,good⟩
  have eq := path_run_exact (Q_P + 64 * K + 7780 * K) ContractAny borrow deref
    sample masters ts empty spent path_located
  change traceRun D d adv kV (Q_P + 64 * K + 7780 * K) pool (pathIDs masters) ts spent sample = _ at eq
  obtain ⟨_, ⟨out, ran, bound, _, _⟩, cover⟩ :=
    path_cover ContractAny borrow deref hChunks sample masters ts empty spent Q (Q_P + 64*K) K
      budget spentBound (Nat.zero_le _) rootBound hkV nd suffix
  have transfer : ∀ event,
      jointHit (fun _ => pathRun (Q_P + 64 * K + 7780 * K) ContractAny borrow deref sample masters ts empty spent)
        (Q_P + 64 * K + 8064 * K) event sample →
      jointHit (traceRun D d adv kV (Q_P + 7844 * K) pool (pathIDs masters) ts spent)
        (Q_P + 8064 * K) event sample := by
    rintro event ⟨x,hx,_,hit⟩
    have same := Result.ok_injective (hx.symm.trans ran)
    subst x
    rw [show Q_P + 7844 * K = Q_P + 64 * K + 7780 * K by omega]
    exact ⟨out, by rw [eq]; exact ran, by omega, hit⟩
  intro run L mem bad
  exact (cover good L mem bad).imp (transfer _) (transfer _)

#print axioms path_trace_cover
end AspisE2E.PortH.G3

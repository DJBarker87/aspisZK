import E2EHarvestReport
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


open AspisE2E.PortH.G1.AttemptPrecharge


open AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (driver_budget project run_exact)


open AspisE2E.HarvestCache (Offer pick offered openedZero offered_global)
open AspisE2E.DriverReplay (winMass win_law jointDomain wins)


theorem reports_collide {r : Report} (hit : r.collides) : GlobalPoseidon2Collision := by
  obtain ⟨w, _, ok⟩ := hit
  cases w with
  | node a b =>
    refine .inl ⟨a.1, a.2, b.1, b.2, ?_, ok.2⟩
    by_cases same : a.1 = b.1
    · exact .inr (fun h => ok.1 (Prod.ext same h))
    · exact .inl same
  | note a b => exact .inr (.inl ⟨a,b,ok⟩)
  | owner k => exact .inr (.inr ⟨k.1,k.2,ok⟩)

theorem report_bounds_iff {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (Q Q_P K : Nat) (g : Bytes → State)
    (size : ∀ H, (eval H driver).1.length ≤ Q)
    (advEq : adv = replayAdversary (project driver contexts) padding)
    (masters : List Ledger) (hkV : kV ≤ K) :
    let ts := fun H => transactions (eval H driver).2
    (∀ H, (observedPoolAttempts pool (ts H)).length ≤ K) →

    let prob := campaignMassPair (jointDomain driver contexts padding D d kV) g
    let p := report driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
    (Poseidon2CR3Bound prob (Q_P + 8064*K) epsP2Coll (reports p Report.collides) ∧
      NoteCommitmentZeroPreimageBound prob (Q_P + 8064*K) epsZeroPreimage (reports p Report.opens)) ↔
    (winMass driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
       JointResult.collision ≤ epsP2Coll (Q_P + 8064*K) ∧
     winMass driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
       JointResult.zero ≤ epsZeroPreimage (Q_P + 8064*K)) := by
  intro ts attempts prob p
  let T := jointDomain driver contexts padding D d kV
  have exactRun := fun s : CampaignSample => report_sample driver contexts transactions padding
    ContractAny borrow deref hChunks Q Q_P K s (size s.1) advEq masters hkV (attempts s.1)
  have coll : prob (reports p Report.collides) = winMass driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) JointResult.collision := by
    rw [← win_law _ _ _ _ _ _ _ _ _ _ _ _ g]
    apply congrArg (campaignMass T g)
    funext H coins
    exact propext (exactRun (H,coins)).2.2.1
  have zero : prob (reports p Report.opens) = winMass driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) JointResult.zero := by
    rw [← win_law _ _ _ _ _ _ _ _ _ _ _ _ g]
    apply congrArg (campaignMass T g)
    funext H coins
    exact propext (exactRun (H,coins)).2.2.2.1
  rw [← coll, ← zero]
  constructor
  · exact fun h => ⟨h.1.2.2,h.2.2.2⟩
  · rintro ⟨hc,hz⟩
    have mono := (campaignMassPair_subadditive T g).1
    exact ⟨⟨mono, fun _ h => reports_collide h, hc⟩,
      ⟨mono, fun _ ⟨pre,_,valid⟩ => ⟨pre,valid⟩, hz⟩⟩

#print axioms report_bounds_iff
end AspisE2E.PortH.G3

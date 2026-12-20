import E2EHarvestReportLaw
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



open AspisV8R19.OracleFiniteSupport
open AspisE2E.DriverReplay (sampled)

/-- Run the actual report program with fresh decoder coins and a single
initially empty memoized oracle. -/
def reportProbability (p : GSConcreteByteDecoderBank.RawCoins → Program Bytes State Report)
    (event : Report → Prop) : ℚ :=
  mean fun coins => lazyMean (p coins) (fun _ => none) fun view => indicator (event view.2)

private theorem pure_tail_support {X Y : Type} (p : Program Bytes State X) (f : X → Y) :
    support (AspisV8R19.OracleProgramOps.bind p fun x => .done (f x)) = support p := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [AspisV8R19.OracleProgramOps.bind, support, ih]

theorem report_support_exact {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    support (report driver contexts transactions pad D d k Q_P K pool ids coins) =
      support (sampled driver contexts pad D d k) := by
  unfold report DriverReplay.run sampled
  rw [pure_tail_support, pure_tail_support]

theorem report_probability_exact {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (event : Report → Prop) (g : Bytes → State) :
    let p := report driver contexts transactions pad D d k Q_P K pool ids
    campaignMassPair (jointDomain driver contexts pad D d k) g (reports p event) =
      reportProbability p event := by
  intro p
  let T := jointDomain driver contexts pad D d k
  unfold campaignMassPair campaignMass reportProbability reports
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  have sub : support (p coins) ⊆ T := by
    unfold p
    rw [report_support_exact]
    exact fun _ h => Finset.mem_union_right _ h
  rw [← AspisRefine.Extension.finite_support_extension_law (p coins) T sub g]
  simp only [extendWith_eq_ext, T]

#print axioms report_support_exact
#print axioms report_probability_exact
end AspisE2E.PortH.G3

import E2EHarvestQuotaReplay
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


open AspisE2E.HarvestCache (Pair Collision offered openedZero pick_valid)

open AspisE2E.PortH.G3.Reached
def quotaReserved (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : (Bytes → State) → List ObservedTransaction13) :=
  quotaRun D d adv k (Q_P + 7844 * K) pool ids ts (fun _ => Q_P + 64 * K)

theorem quota_reports (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13)
    (cache : RecoveryCache) (sound : Sound hits) :
    let out := quotaResult allowance hits charge pool ids ts cache
    (out.collision ↔ offered out) ∧ (out.zero ↔ openedZero out) := by
  let p := quotaProgram pool ids ts cache
  let node := (runP (HarvestLimit.limit (allowance - charge) p)).2.getD none
  have good : ∀ x y, node = some (x,y) → Collision x y := by
    intro x y hx
    unfold node at hx
    rw [runP, HarvestLimit.exact_view] at hx
    dsimp only at hx
    split at hx
    · change (runP p).2 = some (x,y) at hx
      unfold p quotaProgram runP at hx
      rw [finder_exact] at hx
      exact recover_sound _ (valid_eval _) hx
    · cases hx
  constructor
  · change (∃ e ∈ [(node, hits.note, hits.owner)], found e) ↔ _
    simp only [List.mem_singleton, exists_eq_left]
    exact pick_valid hits sound node good
  · exact ⟨fun ⟨p,h⟩ => ⟨p,h,sound.zero _ h⟩, fun ⟨p,h,_⟩ => ⟨p,h⟩⟩

end AspisE2E.PortH.G3
namespace AspisE2E.DriverReplay
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2

open AspisE2E.PortH.G3.Reached
def quotaFinish (D : LiteralByteProtocol.Decoder) (coins : GSConcreteByteDecoderBank.RawCoins)
    (Q_P K : Nat) (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (rows : Tape) : Result JointResult := do
  let cache ← recoveryCache extractSharedPoseidon2 D coins rows
  let checked := traceCheck (traceDeposits pool ids ts) cache (Q_P + 64 * K)
  .ok (quotaResult (Q_P + 7844 * K) checked.1 checked.2 pool ids ts cache)

end AspisE2E.DriverReplay
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P K : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)

open AspisE2E.PortH.G3.Reached
def quotaLive (coins : GSConcreteByteDecoderBank.RawCoins) : Program Bytes State Report :=
  AspisV8R19.OracleProgramOps.bind (receipt pad D d k driver ticks) fun r =>
    .done (present (quotaFinish D coins P K pool ids (tx r.1) r.2))

theorem quota_finish (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = timeline flow a.1 (rustVerdict a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let adv := live flow pad n s w
    let ts := fun H => tx (eval H driver).2
    let old := quotaReserved D d adv k P K pool ids ts a
    let r := (eval a.1 (receipt pad D d k driver ticks)).2
    quotaFinish D a.2 P K pool ids (tx r.1) r.2 = old.2 := by
  intro adv ts old r
  obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv k a
  have got : r = ((eval a.1 driver).2, campaignRunsV D d adv k a.1) :=
    (receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  rw [got]
  simp only [old, quotaReserved, quotaRun, quotaFinder, traceSource, DriverReplay.quotaFinish,
    eval_bind, eval, replay_campaign D d contract, resolved, bind_ok, ts]

theorem quota_returned (a : CampaignSample) (out : JointResult)
    (ran : let r := (eval a.1 (receipt pad D d k driver ticks)).2
      quotaFinish D a.2 P K pool ids (tx r.1) r.2 = .ok out)
    (sound : AspisE2E.PortH.G1.SharedRecovery.Sound out.hits) :
    let p := quotaLive pad D d k P K driver ticks tx pool ids
    (reports p Report.collides a ↔ out.collision) ∧
    (reports p Report.opens a ↔ out.zero) := by
  intro p
  have result : (eval a.1 (p a.2)).2 = present (.ok out) := by
    simp only [p, quotaLive, eval_bind, eval]
    exact congrArg present ran
  unfold reports
  rw [result]
  simp only [DriverReplay.quotaFinish] at ran
  obtain ⟨cache, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ ran
  have exactOut := Result.ok_injective h
  rw [← exactOut] at sound ⊢
  obtain ⟨co, ze⟩ := quota_reports _ _ _ _ _ _ _ sound
  exact ⟨co.symm, ze.symm⟩

#print axioms quota_finish
#print axioms quota_returned
end AspisE2E.Interactive

import E2EHarvestTrace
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


open AspisE2E.PortH.G1.ZeroRecovery AspisE2E.PortH.G1.GhostReplay

def traceCheck (events : List LedgerEvent) (cache : RecoveryCache) (spent : Nat) :
    RecoveryHits × Nat :=
  let (rows, extractCharge) := rowsFromCache events cache
  let checked := eval R0P.poseidonPermutation
    (AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
      recoverZeroAndCollisions notes (selectedKeys rows))
  (checked.2, spent + extractCharge + checked.1.length)

def traceSource (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    (spent : Nat) :
    Program Bytes State (Result RetainedRecovery) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  AspisV8R19.OracleProgramOps.bind (replay model adv k [] [] []) fun runs =>
    .done (do
      let cache ← recoveryCache extractSharedPoseidon2 D coins runs
      .ok ⟨traceCheck events cache spent, runs, cache⟩)

theorem trace_source_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    traceSource D d adv k events coins (own + poolCharge sp (poolRows steps)) =
      replayAndFindRetaining D d adv k events coins steps own := by
  rfl

def traceResult (allowance : Nat) (hits : RecoveryHits) (charge : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13)
    (cache : RecoveryCache) : JointResult :=
  let p := traceProgram pool ids ts cache
  let v := runP (HarvestLimit.limit (allowance - charge) p)
  ⟨hits, [(v.2.getD none, hits.note, hits.owner)], charge + v.1.length⟩

/-- Given the physical transaction trace and already incurred charge, the
remaining SHA program receives no oracle function or proof-bearing ledger. -/
def traceFinder (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k allowance : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : List ObservedTransaction13)
    (spent : Nat) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Program Bytes State (Result JointResult) :=
  let source := traceSource D d adv k (traceDeposits pool ids ts) coins spent
  AspisV8R19.OracleProgramOps.bind source fun result =>
    .done (do
      let out ← result
      .ok (traceResult allowance out.result.1 out.result.2 pool ids ts out.cache))

def traceRun (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k allowance : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat) (s : CampaignSample) :=
  eval s.1 (traceFinder D d adv k allowance pool ids (ts s.1) (spent s.1) s.2)

theorem trace_run_exact (allowance : Nat) (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (s : CampaignSample) (loc : Located masters s.1 (ts s.1)) :
    traceRun D d adv kV allowance pool (staticIDs masters) ts
      (fun H => own H + poolCharge (oracleSpec dc lc H) (poolRows (steps H))) s =
      sweepRun allowance contract borrow deref masters ts steps own s := by
  have result : ∀ hits charge cache,
      traceResult allowance hits charge pool (staticIDs masters) (ts s.1) cache =
      sweepResult allowance hits charge masters s.1 cache := by
    intro hits charge cache
    unfold traceResult sweepResult
    rw [trace_program_exact masters s.1 _ loc]
  simp only [traceRun, traceFinder, trace_deposits_exact contract borrow deref masters s.1 _ loc,
    trace_source_exact, result, sweepRun]

#print axioms trace_run_exact
#print axioms trace_source_exact
end AspisE2E.PortH.G3

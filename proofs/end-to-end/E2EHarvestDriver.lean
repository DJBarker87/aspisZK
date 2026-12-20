import E2EHarvestRounds
import E2EHarvestReserved
set_option autoImplicit false
noncomputable section
namespace AspisE2E.DriverReplay
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2

variable {R : Type}

def project (driver : Program Bytes State R) (contexts : R → List EntryContext) :=
  AspisV8R19.OracleProgramOps.bind driver fun r => .done (contexts r)

def sample (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (pad : EntryContext) (model : Model) (k : Nat) : Program Bytes State (R × Tape) :=
  AspisV8R19.OracleProgramOps.bind (OracleProgramRecording.record driver) fun receipt =>
    AspisV8R19.OracleProgramOps.bind (rounds model (contexts receipt.2) pad k 0 receipt.1)
      fun rows => .done (receipt.2,rows)

/-- With no submission rounds the original replay never asks the driver.
In that case the cost of observing its result is charged separately. -/
theorem sample_exact (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (pad : EntryContext) (model : Model) (k : Nat) (H : Bytes → State) :
    let adv := replayAdversary (project driver contexts) pad
    let old := eval H (replay model adv k [] [] [])
    let r := eval H driver
    eval H (sample driver contexts pad model k) =
      ((if k = 0 then r.1 else []) ++ old.1, (r.2,old.2)) := by
  cases k with
  | zero => simp [sample, rounds, replay, eval_bind, OracleProgramRecording.eval_record, eval]
  | succ n =>
    have old := first_round (project driver contexts) pad model H n
    simp only [sample, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil,
      Nat.succ_ne_zero, if_false, List.nil_append, old]
    simp only [project, eval_bind, eval, List.append_nil]

def finish (D : LiteralByteProtocol.Decoder) (coins : GSConcreteByteDecoderBank.RawCoins)
    (Q_P K : Nat) (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (ts : List ObservedTransaction13) (rows : Tape) : Result JointResult := do
  let cache ← recoveryCache extractSharedPoseidon2 D coins rows
  let checked := traceCheck (traceDeposits pool ids ts) cache (Q_P + 64 * K)
  .ok (traceResult (Q_P + 7844 * K) checked.1 checked.2 pool ids ts cache)

def run (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Program Bytes State (Result JointResult) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  AspisV8R19.OracleProgramOps.bind (sample driver contexts pad model k) fun receipt =>
    .done (finish D coins Q_P K pool ids (transactions receipt.1) receipt.2)

#print axioms sample_exact

theorem run_exact (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (k Q_P K : Nat) (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (s : AspisE2E.CampaignConservation.CampaignSample) :
    let adv := replayAdversary (project driver contexts) pad
    let ts := fun H => transactions (eval H driver).2
    let old := reservedRun D d adv k Q_P K pool ids ts s
    eval s.1 (run driver contexts transactions pad D d k Q_P K pool ids s.2) =
      ((if k = 0 then (eval s.1 driver).1 else []) ++ old.1, old.2) := by
  let adv := replayAdversary (project driver contexts) pad
  obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv k s
  dsimp only [adv] at resolved
  simp only [run, eval_bind, sample_exact, eval, List.append_nil, finish, reservedRun,
    traceRun, traceFinder, traceSource, replay_campaign D d contract, resolved, bind_ok]

#print axioms run_exact
end AspisE2E.DriverReplay

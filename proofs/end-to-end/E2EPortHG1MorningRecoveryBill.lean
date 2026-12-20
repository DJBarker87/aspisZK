import E2EHarvestDriver

set_option autoImplicit false
noncomputable section

namespace AspisE2E.DriverReplay

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Stage2 AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps (eval_bind)
open AspisBlitzRustFinal
open AspisE2E.PortH.G3 AspisE2E.CampaignConservation
open AspisE2E.PoolCostF (result_trichotomy)
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.PortH.G1.NoteOwnerCollision AspisE2E.PortH.G1.GhostReplay
open AspisE2E.HarvestCache (runP)
attribute [local irreducible] R0P.poseidonPermutation

/-- Identify the three charged pieces of recovery on the exact selected tape.
The node search uses the original limiter and the same cache as the other
searches. The subtraction only removes the driver's initial reservation. -/
theorem run_recovery_charge_exact {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (pad : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) (s : CampaignSample)
    (out : JointResult)
    (returned : (eval s.1 (run driver contexts transactions pad D d k Q_P K pool ids s.2)).2 = .ok out) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let receipt := (eval s.1 (sample driver contexts pad model k)).2
    let ts := transactions receipt.1
    ∃ cache, recoveryCache extractSharedPoseidon2 D s.2 receipt.2 = .ok cache ∧
      let rows := (rowsFromCache (traceDeposits pool ids ts) cache).1
      let checked := eval R0P.poseidonPermutation
        (AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
          recoverZeroAndCollisions notes (selectedKeys rows))
      let extractCharge := (cache.map Prod.snd).sum
      let nodeAllowance := Q_P + 7844*K - (Q_P + 64*K + extractCharge + checked.1.length)
      let node := runP (HarvestLimit.limit nodeAllowance (traceProgram pool ids ts cache))
      out.charge - (Q_P + 64*K) = extractCharge + checked.1.length + node.1.length := by
  intro model receipt ts
  have ran : finish D s.2 Q_P K pool ids ts receipt.2 = .ok out := by
    simpa only [run, eval_bind, eval] using returned
  unfold finish at ran
  rcases result_trichotomy (recoveryCache extractSharedPoseidon2 D s.2 receipt.2) with
    ⟨cache, cached⟩ | ⟨err, failed⟩ | diverged
  · refine ⟨cache, cached, ?_⟩
    rw [cached, bind_ok] at ran
    rw [← congrArg JointResult.charge (Result.ok_injective ran)]
    dsimp only [traceResult, traceCheck, rowsFromCache]
    omega
  · rw [failed, bind_fail] at ran
    cases congrArg Result.match ran
  · rw [diverged, bind_div] at ran
    cases congrArg Result.match ran

#print axioms run_recovery_charge_exact
end AspisE2E.DriverReplay

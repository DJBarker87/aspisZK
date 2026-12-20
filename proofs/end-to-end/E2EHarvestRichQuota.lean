import E2EHarvestQuotaReport
import E2EHarvestRichBudget
set_option autoImplicit false
noncomputable section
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

variable {R S : Type} (flow : Rich.Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P K : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)

open AspisE2E.PortH.G3.Reached
theorem rich_quota_finish (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = Rich.timeline flow a.1 (Rich.source a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let adv := Rich.atWorld a.1 (Rich.live flow pad n s w)
    let ts := fun H => tx (eval H driver).2
    let old := quotaReserved D d adv k P K pool ids ts a
    let r := (eval a.1 (receipt pad D d k driver ticks)).2
    quotaFinish D a.2 P K pool ids (tx r.1) r.2 = old.2 := by
  intro adv ts old r
  obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv k a
  have got : r = ((eval a.1 driver).2, campaignRunsV D d adv k a.1) :=
    by
      unfold adv
      rw [Rich.point_runs flow pad n s D d k w contract]
      exact (Rich.receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  rw [got]
  simp only [old, quotaReserved, quotaRun, quotaFinder, traceSource, DriverReplay.quotaFinish,
    eval_bind, eval, replay_campaign D d contract, resolved, bind_ok, ts]

theorem rich_quota_evaluation (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = Rich.timeline flow a.1 (Rich.source a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let width := localWidth k pool (tx (eval a.1 driver).2)
    eval a.1 (quotaReport pad D d k P driver ticks tx pool a.2) =
      eval a.1 (quotaLive pad D d k P width driver ticks tx pool (Reached.roster pool (tx (eval a.1 driver).2)) a.2) := by
  intro width
  have same := (Rich.receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  simp only [quotaReport,quotaLive,eval_bind,eval,same,width]

#print axioms rich_quota_finish
#print axioms rich_quota_evaluation
end AspisE2E.Interactive

import E2EHarvestRichLaw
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
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey)



def jointLoss (coins : GSConcreteByteDecoderBank.RawCoins) (r : R × Tape) : Prop :=
  let ts := tx r.1
  let report := present (quotaFinish D coins P (localWidth k pool ts) pool (Reached.roster pool ts) ts r.2)
  (AspisBlitzRustEmb.rustFails D d r.2 coins ∨ collisionIssued report) ∨ zeroIssued report

def jointProbability : ℚ :=
  mean fun coins => lazyMean (receipt pad D d k driver ticks) (fun _ => none)
    fun view => indicator (jointLoss D d k P tx pool coins view.2)

theorem rich_joint_law (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (T : Finset Bytes) (sub : support (receipt pad D d k driver ticks) ⊆ T)
    (g : Bytes → State)
    (aligned : ∀ H, ticks (eval H driver).2 = Rich.timeline flow H (Rich.source H) n s)
    (cap : ∀ H, ticksCost (ticks (eval H driver).2) ≤ w) :
    let p := quotaReport pad D d k P driver ticks tx pool
    campaignMass T g (fun H coins =>
      (AspisBlitzRustEmb.rustFails D d
        (Rich.runs flow pad n s k w (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) H) coins ∨
       reports p collisionIssued (H,coins)) ∨ reports p zeroIssued (H,coins)) =
      jointProbability pad D d k P driver ticks tx pool := by
  intro p
  unfold campaignMass jointProbability
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  rw [← AspisRefine.Extension.finite_support_extension_law (receipt pad D d k driver ticks) T sub g]
  apply mean_congr
  intro h
  simp only [extendWith_eq_ext, reports, p, quotaReport, eval_bind, eval, jointLoss]
  have same := (Rich.receipt_exact flow pad n s D d k w contract driver ticks
    (AspisRefine.Extension.extendWith T h g) (aligned _) (cap _)).1
  rw [same]

#print axioms rich_joint_law
end AspisE2E.Interactive

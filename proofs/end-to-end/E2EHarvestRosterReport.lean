import E2EHarvestRosterWork
import E2EHarvestIssued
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


open AspisE2E.DriverReplay (Tape finish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey)


def rosterReport (coins : GSConcreteByteDecoderBank.RawCoins) : Program Bytes State Report :=
  AspisV8R19.OracleProgramOps.bind (receipt pad D d k driver ticks) fun r =>
    let ts := tx r.1
    .done (present (finish D coins P (localWidth k pool ts) pool (Reached.roster pool ts) ts r.2))

theorem roster_evaluation (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = timeline flow a.1 (rustVerdict a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let width := localWidth k pool (tx (eval a.1 driver).2)
    eval a.1 (rosterReport pad D d k P driver ticks tx pool a.2) =
      eval a.1 (liveReport pad D d k P width driver ticks tx pool (Reached.roster pool (tx (eval a.1 driver).2)) a.2) := by
  intro width
  have same := (receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  simp only [rosterReport,liveReport,eval_bind,eval,same,width]

private theorem roster_tail_support {X Y : Type} (p : Program Bytes State X) (f : X → Y) :
    support (AspisV8R19.OracleProgramOps.bind p fun x => .done (f x)) = support p := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [AspisV8R19.OracleProgramOps.bind, support, ih]


theorem roster_mass (event : Report → Prop) (g : Bytes → State) :
    let p := rosterReport pad D d k P driver ticks tx pool
    campaignMassPair (liveDomain flow pad n s D d k w driver ticks) g (reports p event) =
      reportProbability p event := by
  intro p
  let T := liveDomain flow pad n s D d k w driver ticks
  unfold campaignMassPair campaignMass reportProbability reports
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  have sub : support (p coins) ⊆ T := by
    unfold p rosterReport
    rw [roster_tail_support]
    exact fun _ h => Finset.mem_union_right _ h
  rw [← AspisRefine.Extension.finite_support_extension_law (p coins) T sub g]
  simp only [extendWith_eq_ext, T]

#print axioms roster_evaluation
#print axioms roster_mass
theorem roster_issued (a : CampaignSample) :
    let p := rosterReport pad D d k P driver ticks tx pool
    (reports p collisionIssued a ↔ reports p Report.collides a) ∧
    (reports p zeroIssued a ↔ reports p Report.opens a) := by
  simp only [reports,rosterReport,eval_bind,eval]
  exact finish_issued _ _ _ _ _ _ _ _

#print axioms roster_issued
end AspisE2E.Interactive

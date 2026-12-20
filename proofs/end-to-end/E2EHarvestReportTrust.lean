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
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)



open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (Evidence found)
open AspisE2E.UtxoConservation
attribute [local irreducible] R0P.poseidonPermutation


/-- The adopted games can use mere issuance. All validity and
monotonicity obligations follow for this algorithm on the shared law. -/
theorem local_trust_iff (g : Bytes → State) (N : Nat) :
    let T := liveDomain flow pad n s D d k w driver ticks
    let p := localReport pad D d k P driver ticks tx pool ids
    (Poseidon2CR3Bound (campaignMassPair T g) N epsP2Coll
        (reports p collisionIssued) ∧
      NoteCommitmentZeroPreimageBound (campaignMassPair T g) N epsZeroPreimage
        (reports p zeroIssued)) ↔
    (reportProbability p Report.collides ≤ epsP2Coll N ∧
      reportProbability p Report.opens ≤ epsZeroPreimage N) := by
  intro T p
  have valid := local_issued pad D d k P driver ticks tx pool ids
  have collision : reports p collisionIssued = reports p Report.collides :=
    funext fun a => propext (valid a).1
  have zero : reports p zeroIssued = reports p Report.opens :=
    funext fun a => propext (valid a).2
  have law := local_mass flow pad n s D d k w P driver ticks tx pool ids
  have mono := (campaignMassPair_subadditive T g).1
  rw [collision,zero,← law Report.collides g,← law Report.opens g]
  constructor
  · exact fun h => ⟨h.1.2.2,h.2.2.2⟩
  · rintro ⟨hc,hz⟩
    exact ⟨⟨mono,fun _ h => reports_collide h,hc⟩,
      ⟨mono,fun _ ⟨pre,_,valid⟩ => ⟨pre,valid⟩,hz⟩⟩

#print axioms local_trust_iff
end AspisE2E.Interactive

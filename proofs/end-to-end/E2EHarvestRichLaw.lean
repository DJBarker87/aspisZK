import E2EHarvestRichQuota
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


private theorem rich_tail_support {X Y : Type} (p : Program Bytes State X) (f : X → Y) :
    support (AspisV8R19.OracleProgramOps.bind p fun x => .done (f x)) = support p := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [AspisV8R19.OracleProgramOps.bind, support, ih]


variable (T : Finset Bytes) (subReceipt : support (receipt pad D d k driver ticks) ⊆ T)
include subReceipt

theorem rich_mass (event : Report → Prop) (g : Bytes → State) :
    let p := quotaReport pad D d k P driver ticks tx pool
    campaignMassPair T g (reports p event) =
      reportProbability p event := by
  intro p
  unfold campaignMassPair campaignMass reportProbability reports
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  have sub : support (p coins) ⊆ T := by
    unfold p quotaReport
    rw [rich_tail_support]
    exact subReceipt
  rw [← AspisRefine.Extension.finite_support_extension_law (p coins) T sub g]
  simp only [extendWith_eq_ext]

open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (Evidence found)
open AspisE2E.UtxoConservation
attribute [local irreducible] R0P.poseidonPermutation


/-- The adopted games can use mere issuance. All validity and
monotonicity obligations follow for this algorithm on the shared law. -/
theorem rich_trust_iff (g : Bytes → State) (N : Nat) :
      let p := quotaReport pad D d k P driver ticks tx pool
    (Poseidon2CR3Bound (campaignMassPair T g) N epsP2Coll
        (reports p collisionIssued) ∧
      NoteCommitmentZeroPreimageBound (campaignMassPair T g) N epsZeroPreimage
        (reports p zeroIssued)) ↔
    (reportProbability p Report.collides ≤ epsP2Coll N ∧
      reportProbability p Report.opens ≤ epsZeroPreimage N) := by
  intro p
  have valid := quota_issued pad D d k P driver ticks tx pool
  have collision : reports p collisionIssued = reports p Report.collides :=
    funext fun a => propext (valid a).1
  have zero : reports p zeroIssued = reports p Report.opens :=
    funext fun a => propext (valid a).2
  have law := rich_mass pad D d k P driver ticks tx pool T subReceipt
  have mono := (campaignMassPair_subadditive T g).1
  rw [collision,zero,← law Report.collides g,← law Report.opens g]
  constructor
  · exact fun h => ⟨h.1.2.2,h.2.2.2⟩
  · rintro ⟨hc,hz⟩
    exact ⟨⟨mono,fun _ h => reports_collide h,hc⟩,
      ⟨mono,fun _ ⟨pre,_,valid⟩ => ⟨pre,valid⟩,hz⟩⟩

#print axioms rich_trust_iff

theorem rich_extract_law (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (g : Bytes → State)
    (aligned : ∀ H, ticks (eval H driver).2 = Rich.timeline flow H (Rich.source H) n s)
    (cap : ∀ H, ticksCost (ticks (eval H driver).2) ≤ w) :
    campaignMass T g (fun H coins => AspisBlitzRustEmb.rustFails D d
      (Rich.runs flow pad n s k w (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) H) coins) =
    mean fun coins => lazyMean (receipt pad D d k driver ticks) (fun _ => none)
      fun view => indicator (AspisBlitzRustEmb.rustFails D d view.2.2 coins) := by
  unfold campaignMass
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  rw [← AspisRefine.Extension.finite_support_extension_law (receipt pad D d k driver ticks) T subReceipt g]
  apply mean_congr
  intro h
  rw [extendWith_eq_ext]
  have same := (Rich.receipt_exact flow pad n s D d k w contract driver ticks
    (AspisRefine.Extension.extendWith T h g) (aligned _) (cap _)).1
  rw [same]

#print axioms rich_extract_law
end AspisE2E.Interactive

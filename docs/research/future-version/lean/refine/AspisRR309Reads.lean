import AspisRR302Prefix

/-! The campaign log is an ordered prefix of the interleaved run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round309
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round297

/-- This bounds all campaign reads by all genNK reads, including honest and verifier reads. -/
theorem campaign_log_length_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
      k [] [])).1.length ≤ (run H (genNK tape C D)).1.length := by
  obtain ⟨tail, ht⟩ := Round302.campaign_log_prefix tape C D fallback H
  rw [ht, List.length_append]
  exact Nat.le_add_right _ _

#print axioms campaign_log_length_le
end AspisRR.Round309
end

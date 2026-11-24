import AspisRR302Prefix
import AspisRR272Cut

/-! The zero-submission cut and campaign are both empty. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round302
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round297

theorem campaign_zero_cut {n : Nat} (tape : Nat → State) (C : CampNK n 0)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (Round272.cut bs).flatMap KBlk.log =
        (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          0 [] [])).1 := by
  obtain ⟨bs, lg, _, _, _, _, sn, _⟩ := genNK_blocks tape C D H
  have hz : bs.filter KBlk.isSub = [] := List.length_eq_zero_iff.mp sn
  refine ⟨bs, lg, ?_⟩
  simp [Round272.cut_no_sub bs hz, RoundKS2.camp, eval]

#print axioms campaign_zero_cut
end AspisRR.Round302
end

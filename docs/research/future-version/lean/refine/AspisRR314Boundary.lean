import AspisRR312Segment
import AspisRR300Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297
open AspisRR.Round300 AspisRR.RoundKSC2 AspisRR.Round312

/-- Each actual campaign boundary consists of the evaluated marked segment,
followed by the selected verifier's reads. -/
theorem campaign_marked_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      let p := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial j
      (originEval H p).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((originEval H p).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2)) := by
  obtain ⟨inp, hi, hc⟩ := campaign_boundaries tape C D fallback H j hj
  have he := eraseOrigin_eval H (originSegment (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 Round168.Fixed.initial j)
  rw [erase_originSegment] at he
  refine ⟨inp, ?_, ?_⟩
  · simpa only [he] using hi
  · simpa only [he] using hc

#print axioms campaign_marked_boundary
end AspisRR.Round314
end

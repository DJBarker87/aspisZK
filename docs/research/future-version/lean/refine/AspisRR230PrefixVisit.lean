import AspisRR228Class

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round230
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- A call block before the selected submission supplies a visit in the selected prefix. -/
theorem prefix_call_visit (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (before between after : List KBlk)
    (S CL : List (Bytes × State)) (w : Invocation SRun)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (good : GoodK tape D H
      (before ++ KBlk.call S CL w :: (between ++ KBlk.sub L inp ok V :: after)) 0) :
    w ∈ (before ++ KBlk.call S CL w :: between).flatMap KBlk.vis ∧
    w.publicInput = Round155.fixedPublic ∧
    w.history.replies.length = (before.filter KBlk.isCall).length ∧
    w.call = callRecN tape H w.history (before.filter KBlk.isCall).length ∧
    CL = Round163Core.jointLog (saltsN tape w.history)
      (baseN (before.filter KBlk.isCall).length) 18 H Round155.fixedPublic := by
  obtain ⟨_, hp, hh, hc, hl, _⟩ := good_splitK tape D H before
    (between ++ KBlk.sub L inp ok V :: after) S CL w 0 good
  simp only [Nat.zero_add] at hh hc hl
  refine ⟨?_, hp, hh, hc, hl⟩
  simp [List.flatMap_append, KBlk.vis]

#print axioms prefix_call_visit
end AspisRR.Round230
end
